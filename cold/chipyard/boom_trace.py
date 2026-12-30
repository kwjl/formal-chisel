"""Replay sparse initial-state witnesses on the exact imported transition cones.

Replay generates Lean definitions for every live expression, sharing only
identical terms. Kernel reduction checks the concrete traces. A separate
bit-vector proof checks the invariant used for the CSR updates.
"""

import json
import re

from boom_equiv import Transition, _VAR
from state_layout import plan, project


# All unlisted initial bits and all input samples (including reset) are zero.
# The original extra native flag has been eliminated in synthesis.
_INITIAL = {
    "core.alu_iss_unit.col_1.is_available_5": 1,
    "core.alu_iss_unit.col_sels_0": 1,
    "core.fp_pipeline.fp_issue_unit.is_available_11": 1,
    "core.mem_iss_unit.is_available_7": 1,
    "core.rob.rob_head": 5,
    "core.rob.rob_tail": 5,
    "core.unq_iss_unit.is_available_7": 1,
    "dcache.meta_0.rst_cnt": 64,
    "lsu.hella_state": 1,
    "ptw.s2_valid": 1,
    "ptw.s2_valid_vec": 1,
    "ptw.state": 2,
}
_FLAG = "ptw.r_req_vstage1"
_SOURCE = "frontend.tlb.r_vstage1_en"
_OUTPUT = "auto_trace_source_out_custom_rob_empty"


def replay(native, ref, mapping, initial, flag, output, edges, *, reset_update=False):
    """Replay zero inputs, or inspect a single state update with reset asserted."""
    widths = dict(native.signature["state"])
    right = dict(ref.signature["state"])
    if flag is not None and (widths.get(flag) != 1 or flag in right):
        raise ValueError("expected an independent native-only flag")
    if any(k not in right or k not in widths or not 0 <= v < (1 << widths[k])
           for k, v in initial.items()):
        raise ValueError("unmatched or out-of-range initial assignment")
    if reset_update:
        if edges != 0 or output not in right or widths.get(output) != right[output]:
            raise ValueError("expected one reset update of a matching state field")
        size = right[output]
    elif edges < 0 or dict(ref.signature["outputs"]).get(output) != 1:
        raise ValueError("expected a single output bit and a nonnegative depth")
    else:
        size = edges + 1

    lines = []
    definitions = {}

    def define(term):
        # Identical terms can share a definition across cycles and backends.
        if term not in definitions:
            dependent = re.search(r"\bflag\b", term)
            arg = " (flag : BitVec 1)" if dependent else ""
            key = f"w{len(definitions)}"
            lines.append(f"def {key}{arg} := {term}")
            definitions[term] = f"({key} flag)" if dependent else key
        return definitions[term]

    def start(kind, name, w):
        if kind == "inputs":
            return f"(BitVec.ofNat {w} {int(reset_update and name == 'reset')})"
        if name == flag:
            return "flag"
        size = widths[name]
        word = f"(BitVec.ofNat {size} {initial.get(name, 0)})"
        if size != w:
            return define(project(mapping["memories"][name], word))
        return word

    def unroll(t):
        # Each inner layer supplies all the state at the following edge.
        # Collect observations at intermediate edges in the same run.
        layers = []
        names = [output]
        for _ in range(edges + 1):
            code, results, pins = t.cone(names)
            layers.append((code, dict(zip(names, results, strict=True)), pins))
            names = [output] + sorted(n for kind, n, _ in pins.values() if kind == "state")
        state = {}
        samples = []
        for i, (code, results, pins) in enumerate(reversed(layers)):
            env = {var: state[n] if i and kind == "state" else start(kind, n, w)
                   for var, (kind, n, w) in pins.items()}

            def apply(expr):
                term = _VAR.sub(lambda match: env[match[0]], expr)
                return term if expr in env else define(term)

            for key, expr in code:
                env[key] = apply(expr)
            state = {k: apply(expr) for k, expr in results.items()}
            samples.append(state[output])
        return " ++ ".join(samples)

    hw, firrtl = unroll(native), unroll(ref)
    arg = ""
    if flag is not None:
        if "flag" not in hw or "flag" in firrtl:
            raise ValueError("witness flag is not in the native output cone")
        arg = " (flag : BitVec 1)"
    lines.extend([f"def native{arg} : BitVec {size} := {hw}",
                  f"def reference : BitVec {size} := {firrtl}"])
    return "\n".join(lines)


def prove_boundary(a, hw, b, firrtl, digests, out, lean):
    native, ref = Transition(a, hw, "hw"), Transition(b, firrtl, "firrtl")
    for name in (_FLAG, _SOURCE):
        if name in native.results or name in ref.results:
            raise ValueError(f"unexpected residual stage-one flag {name}")
    body = replay(native, ref, plan(a, b), _INITIAL, None, _OUTPUT, 2)
    code = f"""import Init
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- Output {_OUTPUT} at edges 0, 1, 2, high bit first.
-- Initial native state {json.dumps(_INITIAL, sort_keys=True)}.
-- All other initial bits and external inputs zero. Reference starts projected.
-- The former extra {_FLAG} and {_SOURCE} registers no longer exist.
namespace BoomTraceBoundary
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
{body}

theorem repaired_example : native = reference ∧
    BitVec.getLsbD native 0 = false ∧ BitVec.getLsbD reference 0 = false := by
  decide +kernel
end
end BoomTraceBoundary
"""
    lean(out, "BoomTraceBoundary.lean", code, module=True, export=False)
    print("PASS previous two-edge ROB empty counterexample now agrees without reset", flush=True)
    return out / "BoomTraceBoundary.lean"


def prove_reset_state(a, hw, b, firrtl, digests, out, lean):
    """Test the candidate state relation on the reset edge, before discarding any bits."""
    native, ref = Transition(a, hw, "hw"), Transition(b, firrtl, "firrtl")
    initial = {"core.csr.reg_medeleg": 1, "core.csr_io_exception_REG": 1, "core.csr_io_pc_REG": 2}
    flag, target = "core.csr.reg_rnmie", "core.csr.reg_mepc"
    if dict(a["inputs"]).get("reset") != 1:
        raise ValueError("missing reset")
    body = replay(native, ref, plan(a, b), initial, flag, target, 0, reset_update=True)
    code = f"""import Init
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- {target} immediately after one edge with reset high. Other inputs zero.
-- Initial matching state {json.dumps(initial, sort_keys=True)}.
-- {flag} is the free native bit. All remaining state starts at zero.
namespace BoomResetState
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
{body}

-- Internal register only. This does not refute observable trace equality.
theorem first_edge : native 0 = 2 ∧ reference = 0 ∧ native 1 = reference := by
  decide +kernel
end
end BoomResetState
"""
    lean(out, "BoomResetState.lean", code, module=True, export=False)
    print("LIMIT Lean refuted equal mepc immediately after reset for arbitrary initial rnmie", flush=True)


def prove_csr_invariant(a, hw, b, firrtl, digests, out, lean):
    """Discharge native-only CSR assumptions after reset and compare trap updates."""
    from boom_equiv import miter
    native, ref = Transition(a, hw, "hw"), Transition(b, firrtl, "firrtl")
    targets = ["core.csr.reg_mepc", "core.csr.reg_mtval"]
    _, _, pins = native.cone(targets)
    widths = {n: w for k, n, w in pins.values() if k == "state" and n not in ref.results}
    flag = "core.csr.reg_rnmie"
    if widths.get(flag) != 1 or len(widths) != 28:
        raise ValueError("unexpected trap-register support")
    order = sorted(widths.keys() - {flag}) + [flag]
    terms, updates, sources = native.cone(order)
    names = {}
    lo = 0
    for name in reversed(order):
        names[name] = f"(BitVec.extractLsb' {lo} {widths[name]} q)"
        lo += widths[name]
    symbols = {}
    for key, (kind, path, bits) in sources.items():
        if (kind, path, bits) == ("inputs", "reset", 1):
            symbols[key] = "rst"
        elif kind == "state" and path in names:
            symbols[key] = names[path]
        else:
            raise ValueError(f"open CSR reset dependency {path}")

    def translate(term):
        return _VAR.sub(lambda m: symbols.get(m[0], m[0]), term)

    rows = "".join(f"  let {key} := {translate(term)}\n" for key, term in terms)
    result = " ++ ".join(map(translate, updates))
    compare, _ = miter(native, ref, plan(a, b), targets, state=True, required_state=(order, 1))
    code = f"""import Std.Tactic.BVDecide
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- State high to low {json.dumps([(k, widths[k]) for k in order])}
namespace BoomCsrReset
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
abbrev State := BitVec {lo}
noncomputable def step (q : State) (rst : BitVec 1) : State :=
{rows}  ({result})

theorem establish (q : State) : step q 1 = 1 := by
  dsimp only [step]
  bv_decide

theorem preserve (rst : BitVec 1) : step 1 rst = 1 := by
  dsimp only [step]
  bv_decide

noncomputable def run (q : State) : List (BitVec 1) → State
  | [] => q
  | r :: rs => run (step q r) rs

theorem invariant (q : State) (rs : List (BitVec 1)) : run q (1 :: rs) = 1 := by
  rw [run, establish]
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [run, preserve, ih]

-- Remaining mapped reads must agree on the edge being compared.
{compare}
end BoomCsrReset
"""
    lean(out, "BoomCsrReset.lean", code, module=True, export=False)
    print(f"PASS {len(order)} native CSR invariants and conditional mepc/mtval updates", flush=True)
