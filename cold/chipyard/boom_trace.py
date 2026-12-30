"""Replay sparse initial-state witnesses on the exact imported transition cones.

Generate Lean definitions for every live expression, sharing only identical
terms. There is no simulator, solver or precomputed intermediate state in the
certificate. A disagreement here refutes arbitrary-start equivalence under
the checked field map. It need not be reachable after a hardware reset.
"""

import json
import re

from boom_equiv import Transition, _VAR
from state_layout import plan, project


# All unlisted initial bits and all input samples (including reset) are zero.
# The extra native flag is varied independently in the two Lean evaluations.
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


def replay(native, ref, mapping, initial, flag, output, edges):
    """Unroll one output over a shared input stream of zeros, with a free bit."""
    widths = dict(native.signature["state"])
    right = dict(ref.signature["state"])
    if widths.get(flag) != 1 or flag in right:
        raise ValueError("expected an independent native-only flag")
    if any(k not in right or k not in widths or not 0 <= v < (1 << widths[k])
           for k, v in initial.items()):
        raise ValueError("unmatched or out-of-range initial assignment")
    if edges < 0 or dict(ref.signature["outputs"]).get(output) != 1:
        raise ValueError("expected a single output bit and a nonnegative depth")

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
            return f"(BitVec.ofNat {w} 0)"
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
    if "flag" not in hw or "flag" in firrtl:
        raise ValueError("witness flag is not in the native output cone")
    lines.extend([f"def native (flag : BitVec 1) : BitVec {edges + 1} := {hw}",
                  f"def reference : BitVec {edges + 1} := {firrtl}"])
    return "\n".join(lines)


def _initial_invariant(t):
    """Check the PTW and ITLB updates for all values of the control predicates."""
    selected = [_FLAG, _SOURCE]
    _, roots, pins = t.cone(selected)
    regs = {k: ("q.1" if n == _FLAG else "q.2")
            for k, (kind, n, w) in pins.items() if kind == "state" and n in selected and w == 1}
    guards = {}

    def abstract(expr):
        # Each cut is a Boolean guard quantified over *both* values. Retain
        # the actual data arms, including literals and state aliases.
        def replace(m):
            key = m[0]
            if key in regs:
                return regs[key]
            if key in t.nodes:
                if t.nodes[key] in ("true", "false"):
                    return t.nodes[key]
                if expr[m.end():].startswith((" then ", " && ")):
                    return f"(g {guards.setdefault(key, len(guards))})"
            raise ValueError(f"unexpected state dependency {key} in stage-one update")
        return _VAR.sub(replace, expr)

    a, b = map(abstract, roots)
    return f"""
-- Joint state {json.dumps(selected)}, update roots {json.dumps(roots)}
-- Arbitrary Boolean controls {json.dumps(guards, sort_keys=True)}
abbrev Pair := BitVec 1 × BitVec 1
abbrev Controls := Nat → Bool
def advance (q : Pair) (g : Controls) : Pair := ({a}, {b})

theorem stable (g : Controls) : advance (0, 0) g = (0, 0) := by
  simp [advance]

theorem invariant (gs : List Controls) : gs.foldl advance (0, 0) = (0, 0) := by
  induction gs with
  | nil => rfl
  | cons g tail ih => rw [List.foldl_cons, stable, ih]
"""


def prove_boundary(a, hw, b, firrtl, digests, out, lean):
    native, ref = Transition(a, hw, "hw"), Transition(b, firrtl, "firrtl")
    body = replay(native, ref, plan(a, b), _INITIAL, _FLAG, _OUTPUT, 2)
    code = f"""import Init
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- Output {_OUTPUT} at edges 0, 1, 2, high bit first.
-- Initial native state {json.dumps(_INITIAL, sort_keys=True)} and {_FLAG} = flag.
-- All other initial bits and external inputs zero. Reference starts projected.
namespace BoomTraceBoundary
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
{body}

theorem divergence :
    BitVec.extractLsb' 1 2 (native 1) = BitVec.extractLsb' 1 2 reference ∧
    BitVec.getLsbD (native 1) 0 = true ∧ BitVec.getLsbD reference 0 = false := by
  decide +kernel

theorem unrestricted_false : ¬ (∀ flag, native flag = reference) := by
  intro h
  have different := divergence.2.1
  rw [h, divergence.2.2] at different
  contradiction

theorem repaired_example : native 0 = reference := by decide +kernel
{_initial_invariant(native)}
end
end BoomTraceBoundary
"""
    lean(out, "BoomTraceBoundary.lean", code, module=True, export=False)
    print("PASS Lean refuted unrestricted BOOM trace equality at ROB empty after two edges "
          "and checked the stage-one invariant", flush=True)
    return out / "BoomTraceBoundary.lean"
