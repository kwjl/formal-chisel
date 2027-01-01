"""Prove whole-module two-state equivalence of two fresh CIRCT SV exports."""

import hashlib
import json
import subprocess
from pathlib import Path

from comb_proof import TRANSLATOR


def paired(body):
    """Split the source and replay streams. Preserve their final newlines."""
    streams = []
    for _ in range(2):
        code, marker, tail = body.partition(b"outputs\n")
        results, newline, body = tail.partition(b"\n")
        if not (marker and results and newline):
            raise ValueError("incomplete CIRCT export")
        streams.append(code + marker + results + newline)
    return streams[0], streams[1], body


def _translate(folder: Path, top: str, name: str, *, layout=False, memory_inputs=False, certificate=None):
    filelist = folder / "filelist.f"
    files = filelist.read_text().splitlines() if filelist.exists() else sorted(
        item.name for item in folder.iterdir() if item.suffix in (".sv", ".v")
    )
    # Release CIRCT writes the inline Verilog resource as ./plusarg_reader.v.
    # Permit one current-directory prefix, still rejecting paths and escapes.
    files = [f.removeprefix("./") for f in files]
    if not files or any(Path(f).name != f or not f.endswith((".sv", ".v")) for f in files):
        raise ValueError(f"Invalid equivalence file list for {top}")
    rtl = b"\n".join((folder / f).read_bytes() for f in files)
    flags = ["--state-layout"] if layout else []
    if memory_inputs:
        flags.append("--memory-inputs")
    if certificate is not None:
        if not layout:
            raise ValueError("symbolic export requires a state layout")
        flags.append("--paired-replay")
    result = subprocess.run(
        [TRANSLATOR, "--transition", "--signature", *flags, top, name, "-"],
        input=rtl, capture_output=True, timeout=180 if layout else 60, check=False,
    )
    if result.returncode:
        raise ValueError(f"CIRCT cannot translate {top}: {result.stderr.decode(errors='replace')}")
    header, body = result.stdout.split(b"\n", 1)
    sig = json.loads(header)
    if certificate is not None:
        named, replay, body = paired(body)
        abi = {key: sig[key] for key in ("clock", "inputs", "outputs", "state")}
        prefix = json.dumps(abi, separators=(",", ":")).encode() + b"\n"
        (certificate / f"{name}.ssa").write_bytes(prefix + named)
        (certificate / f"{name}.ops").write_bytes(prefix + replay)
    return sig, body.decode(), hashlib.sha256(rtl).hexdigest()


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
    # Definitional equality still goes through the kernel. Avoid loading
    # the SAT tactic when the imported terms differ only by definition name.
    same = hw.removeprefix("def hw ") == firrtl.removeprefix("def firrtl ")
    library = "Init" if same else "Std.Tactic.BVDecide"
    check = "rfl" if same else """by
  first
  | rfl
  | simp only [hw, firrtl, Prod.mk.injEq] <;> bv_decide"""

    # Keep HDL identifiers in escaped provenance comments only. Every output
    # and next-state bit participates in the miter, with no arbitrary cuts.
    return f"""import {library}
-- CIRCT top {json.dumps(top)}
-- Transition ABI {json.dumps(signature, sort_keys=True)}
-- SHA256 of the ordered SV input to each translation {json.dumps(digests, sort_keys=True)}
namespace HWEquiv
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

{hw}
{firrtl}
theorem transition{binders} :
    hw{call} = firrtl{call} := {check}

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
  exact congrArg (fun f => evaluate f q i) equal

def run (f : Circuit) (q : State) : List Inputs → List Outputs × State
  | [] => ([], q)
  | i :: tail =>
    let now := evaluate f q i
    let later := run f now.2 tail
    (now.1 :: later.1, later.2)

theorem runCongr (f g : Circuit) (step : ∀ q i, evaluate f q i = evaluate g q i)
    (q : State) (xs : List Inputs) : run f q xs = run g q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons i tail ih => rw [run, run, step, ih]

theorem trace (q : State) (xs : List Inputs) :
    run hw q xs = run firrtl q xs := runCongr hw firrtl step q xs

end HWEquiv
"""


def _split(names, var):
    # Let-bind one product at a time. This avoids expanding large tuple
    # patterns into deeply nested pattern matches inside a SAT goal.
    lines = []
    for i, name in enumerate(names):
        arg = var if i == 0 else f"{var}{i}"
        if i < len(names) - 1:
            lines.append(f"  let {name} := {arg}.1")
            lines.append(f"  let {var}{i+1} := {arg}.2")
        else:
            lines.append(f"  let {name} := {arg}")
    return "\n".join(lines)


def _extension(top, signature, reference, hw, firrtl, digests):
    """Prove a simulation when FIRRTL DCE drops native register fields.

    All native state, including the additional fields, is universally
    quantified. If any extra field changes a port or a corresponding next
    register, the simulation must fail even for unreachable initial values.
    """
    ins, outs, state = [signature[key] for key in ("inputs", "outputs", "state")]
    ref = reference["state"]
    inp = [f"x{i}" for i in range(len(ins))]
    states = [f"s{i}" for i in range(len(state))]
    keep = [states[state.index(v)] for v in ref]
    project = _split([name if name in keep else "_" + name for name in states], "q")

    def step(name, ty, st):
        results = [f"v{i}" for i in range(len(outs) + len(st))]
        split = _tuple([_tuple(results[:len(outs)]), _tuple(results[len(outs):])])
        return f"""
def {name}Step ({'q' if st else '_q'} : {ty}) ({'i' if ins else '_i'} : Inputs) : Outputs × {ty} :=
{_split(inp, 'i')}
{_split(st, 'q')}
  let r := {name} {" ".join(inp + st)}
{_split(results, 'r')}
  {split}
"""

    return f"""import Std.Tactic.BVDecide
-- CIRCT top {json.dumps(top)}
-- Transition ABI {json.dumps(signature, sort_keys=True)}
-- FIRRTL ABI {json.dumps(reference, sort_keys=True)}
-- SHA256 of the ordered SV input to each translation {json.dumps(digests, sort_keys=True)}
namespace HWEquiv
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

{hw}
{firrtl}

abbrev Inputs := {_type(ins)}
abbrev Outputs := {_type(outs)}
abbrev State := {_type(state)}
abbrev RefState := {_type(ref)}

def project (q : State) : RefState :=
{project}
  {_tuple(keep)}

def trim {{α : Type}} (p : α × State) := (p.1, project p.2)
{step("hw", "State", states)}
{step("firrtl", "RefState", keep)}
theorem transition (q : State) (i : Inputs) :
    trim (hwStep q i) = firrtlStep (project q) i := by
  first
  | rfl
  | simp only [trim, project, hwStep, firrtlStep, hw, firrtl, Prod.mk.injEq] <;> bv_decide

def run {{σ : Type}} (f : σ → Inputs → Outputs × σ) (q : σ) : List Inputs → List Outputs × σ
  | [] => ([], q)
  | i :: tail =>
    let now := f q i
    let later := run f now.2 tail
    (now.1 :: later.1, later.2)

theorem runCongr (f : State → Inputs → Outputs × State) (g : RefState → Inputs → Outputs × RefState)
    (step : ∀ q i, trim (f q i) = g (project q) i) (q : State) (xs : List Inputs) :
    trim (run f q xs) = run g (project q) xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons i tail ih =>
    rw [run, run, ← step]
    simp only [trim] at ih ⊢
    rw [← ih]

theorem trace (q : State) (xs : List Inputs) :
    trim (run hwStep q xs) = run firrtlStep (project q) xs :=
  runCongr hwStep firrtlStep transition q xs
end HWEquiv
"""


def prove(native: Path, reference: Path, top: str, out: Path, lean):
    """Check output traces and the feedback state from corresponding initial states.

    Inputs are complete split SV products, each reimported from scratch.
    The clock is implicit in each edge and must have the same name. All
    other interface fields use exact names and widths. The BOOM proof
    compares the complete observable state and projects repacked memories.
    """
    full = top == "BoomTile"
    sig, hw, hw_digest = _translate(native, top, "hw", layout=full)
    expected, firrtl, ref_digest = _translate(reference, top, "firrtl", layout=full)
    digests = {"hw": hw_digest, "firrtl": ref_digest}
    if full and sig["state"] != expected["state"]:
        # In the pinned BOOM synthesis builds the register layouts differ.
        # Require closure over every observable field of both imports. Any
        # failed projection, bank or wiring proof aborts publication.
        from boom_equiv import prove_outputs
        from state_layout import plan, proof
        mapping = plan(sig, expected)
        lean(out, "StateLayout.lean", proof(mapping, digests), module=True, export=False)
        prove_outputs(sig, hw, expected, firrtl, digests, out, lean, complete=True)
        (out / "BoomFullTrace.lean").replace(out / "HWEquiv.lean")
        return
    # Local lets are specific to each implementation, outside the boundary ABI.
    sig.pop("let_widths", None)
    expected.pop("let_widths", None)
    if sig == expected:
        code = _proof(top, sig, hw, firrtl, digests)
    elif (dict(sig, state=expected["state"]) == expected and
          set(map(tuple, expected["state"])) <= set(map(tuple, sig["state"]))):
        code = _extension(top, sig, expected, hw, firrtl, digests)
    else:
        raise ValueError(f"CIRCT transition signature mismatch for {top}: {sig} vs {expected}")
    lean(out, "HWEquiv.lean", code, module=True, export=False)
