"""Replay sparse initial-state witnesses on the exact imported transition cones.

Replay generates Lean definitions for every live expression, sharing only
identical terms. Kernel reduction checks the concrete traces. A separate
bit-vector proof checks the actual trap updates with arbitrary inputs.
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
    observed = list(output) if isinstance(output, tuple) else [output]
    if reset_update:
        if edges != 0 or not observed or any(n not in right or widths.get(n) != right[n] for n in observed):
            raise ValueError("expected one reset update of a matching state field")
        size = sum(right[n] for n in observed)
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
        names = observed
        for _ in range(edges + 1):
            code, results, pins = t.cone(names)
            layers.append((code, dict(zip(names, results, strict=True)), pins))
            names = observed + sorted(n for kind, n, _ in pins.values() if kind == "state")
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
            samples.extend(state[name] for name in observed)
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
    """Replay the old mismatch, then compare trap updates without an initialization premise."""
    from boom_equiv import miter
    native, ref = Transition(a, hw, "hw"), Transition(b, firrtl, "firrtl")
    initial = {"core.csr.reg_medeleg": 1, "core.csr_io_exception_REG": 1, "core.csr_io_pc_REG": 2}
    flag = "core.csr.reg_rnmie"
    targets = ["core.csr.reg_mepc", "core.csr.reg_mtval", "core.csr.reg_dpc"]
    mapping = plan(a, b)
    if dict(a["inputs"]).get("reset") != 1 or flag in native.results or flag in ref.results:
        raise ValueError("unexpected CSR reset interface")
    body = replay(native, ref, mapping, initial, None, targets[0], 0, reset_update=True)
    compare, pins = miter(native, ref, mapping, targets, state=True)
    if any(k == "state" and n not in ref.results for k, n, _ in pins):
        raise ValueError("unexpected native-only read in trap updates")
    code = f"""import Std.Tactic.BVDecide
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- {targets[0]} immediately after one edge with reset high. Other inputs zero.
-- Initial matching state {json.dumps(initial, sort_keys=True)}.
-- All remaining state starts at zero. Neither export contains {flag}.
namespace BoomResetState
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
{body}

theorem first_edge : native = 0 ∧ reference = 0 := by
  decide +kernel
end

-- All mapped states and all inputs, including arbitrary reset.
{compare}
end BoomResetState
"""
    lean(out, "BoomResetState.lean", code, module=True, export=False)
    print("PASS former mepc reset counterexample and unrestricted mepc/mtval/dpc updates", flush=True)


def prove_issue_boundary(a, hw, b, firrtl, digests, out, lean):
    """Check the difference in raw issue state together with its validity bit."""
    native, ref = Transition(a, hw, "hw"), Transition(b, firrtl, "firrtl")
    initial = {
        "core.alu_iss_unit.col_0.io_dis_uops_0_ready_REG": 1,
        "core.alu_iss_unit.col_sels_0": 1,
        "core.fp_pipeline.fp_issue_unit.io_dis_uops_0_ready_REG": 1,
        "core.fp_rename_stage.busytable.wakeups_wu_bits_REG_uop_pdst": 47,
        "core.fp_rename_stage.busytable.wakeups_wu_valid_REG": 1,
        "core.fp_rename_stage.r_uop_lrs1_rtype": 1,
        "core.fp_rename_stage.r_uop_prs1": 47,
        "core.mem_iss_unit.io_dis_uops_0_ready_REG": 1,
        "core.rename_stage.r_uop_dst_rtype": 1,
        "core.rename_stage.r_uop_iq_type_2": 1,
        "core.rename_stage.r_uop_lrs1_rtype": 1,
        "core.rename_stage.r_valid": 1,
        "core.rob.rob_state": 1,
        "core.unq_iss_unit.io_dis_uops_0_ready_REG": 1,
    }
    flag = "core.fp_rename_stage.busytable.wakeups_wu_bits_REG_rebusy"
    slot = "core.alu_iss_unit.col_0.slots_13."
    outputs = (slot + "slot_valid", slot + "slot_uop_prs1_busy")
    body = replay(native, ref, plan(a, b), initial, flag, outputs, 0, reset_update=True)
    code = f"""import Init
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- Reset high, all other inputs zero. The native flag is {flag}.
-- Shared initial assignments {json.dumps(initial, sort_keys=True)}. Other bits zero.
-- Next state, high to low {json.dumps(outputs)}.
namespace BoomIssueBoundary
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
{body}

theorem reset : native 1 = 1 ∧ reference = 0 ∧ native 0 = reference := by
  decide +kernel

-- The stale operand bit is in an invalid slot at this edge.
theorem invalid : BitVec.getLsbD (native 1) 1 = false ∧
    BitVec.getLsbD reference 1 = false := by
  rw [reset.1, reset.2.1]
  decide
end
end BoomIssueBoundary
"""
    lean(out, "BoomIssueBoundary.lean", code, module=True, export=False)
    print("LIMIT raw issue busy differs on reset, both slot-valid bits are zero", flush=True)
