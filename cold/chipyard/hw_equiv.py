"""Prove whole-module two-state equivalence of two fresh CIRCT SV exports."""

import hashlib
import json
import subprocess
from pathlib import Path

from comb_proof import TRANSLATOR


def _translate(folder: Path, top: str, name: str):
    filelist = folder / "filelist.f"
    files = filelist.read_text().splitlines() if filelist.exists() else sorted(
        item.name for item in folder.glob("*.sv")
    )
    if not files or any(Path(f).name != f or not f.endswith(".sv") for f in files):
        raise ValueError(f"Invalid equivalence file list for {top}")
    rtl = b"\n".join((folder / f).read_bytes() for f in files)
    result = subprocess.run(
        [TRANSLATOR, "--transition", "--signature", top, name, "-"],
        input=rtl, capture_output=True, timeout=60, check=False,
    )
    if result.returncode:
        raise ValueError(f"CIRCT cannot translate {top}: {result.stderr.decode(errors='replace')}")
    header, body = result.stdout.decode().split("\n", 1)
    return json.loads(header), body, hashlib.sha256(rtl).hexdigest()


def _type(ports):
    return " × ".join(f"BitVec {width}" for _, width in ports) or "Unit"


def _unpack(names, var):
    return f"  let {_tuple(names)} := {var}\n" if names else ""


def _tuple(items):
    return "(" + ", ".join(items) + ")"


def _proof(top, signature, hw, firrtl, digests):
    inputs, outputs, state = (signature[key] for key in ("inputs", "outputs", "state"))
    pins = inputs + state
    args = [f"p{j}" for j in range(len(pins))]
    binders = "".join(f" ({arg} : BitVec {port[1]})" for arg, port in zip(args, pins, strict=True))
    call = "".join(" " + arg for arg in args)
    # Bind each tuple once. Spelling every argument as i.2.2...1
    # made the proof source quadratic in the number of pins.
    results = outputs + state
    fields = [f"v{j}" for j in range(len(results))]
    split = f"({_tuple(fields[:len(outputs)])}, {_tuple(fields[len(outputs):])})"
    abi = "".join(f"BitVec {bits} → " for _, bits in pins) + _type(results)
    unpack = _unpack(args[:len(inputs)], "i") + _unpack(args[len(inputs):], "q")
    ext = f"    funext{call}\n" if args else ""

    # Keep HDL identifiers in escaped provenance comments only. Every output
    # and next-state bit participates in the miter, with no arbitrary cuts.
    return f"""import Std.Tactic.BVDecide
-- CIRCT top {json.dumps(top)}
-- Transition ABI {json.dumps(signature, sort_keys=True)}
-- SHA256 of the ordered SV input to each translation {json.dumps(digests, sort_keys=True)}
namespace HWEquiv
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

{hw}
{firrtl}
theorem transition{binders} :
    hw{call} = firrtl{call} := by
  first
  | rfl
  | simp only [hw, firrtl, Prod.mk.injEq] <;> bv_decide

abbrev Inputs := {_type(inputs)}
abbrev Outputs := {_type(outputs)}
abbrev State := {_type(state)}

abbrev Circuit := {abi}

def evaluate (f : Circuit) ({"q" if state else "_q"} : State) ({"i" if inputs else "_i"} : Inputs) :
    Outputs × State :=
{unpack}  let {_tuple(fields)} := f{call}
  {split}

theorem step (q : State) (i : Inputs) : evaluate hw q i = evaluate firrtl q i := by
  have equal : hw = firrtl := by
{ext}    exact transition{call}
  rw [equal]

def run (f : Circuit) (q : State) : List Inputs → List Outputs × State
  | [] => ([], q)
  | i :: tail =>
    let now := evaluate f q i
    let later := run f now.2 tail
    (now.1 :: later.1, later.2)

theorem trace (q : State) (xs : List Inputs) :
    run hw q xs = run firrtl q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons i tail ih => rw [run, run, step, ih]

end HWEquiv
"""


def prove(native: Path, reference: Path, top: str, out: Path, lean):
    """Check every output and next register over arbitrary common initial states.

    Inputs are complete split SV products, each reimported from scratch.
    The clock is implicit in each edge and must have the same name. All
    other interface and state fields are aligned by exact name and width.
    """
    sig, hw, hw_digest = _translate(native, top, "hw")
    expected, firrtl, ref_digest = _translate(reference, top, "firrtl")
    if sig != expected:
        raise ValueError(f"CIRCT transition signature mismatch for {top}: {sig} vs {expected}")
    code = _proof(top, sig, hw, firrtl, {"hw": hw_digest, "firrtl": ref_digest})
    lean(out, "HWEquiv.lean", code, module=True, export=False)
