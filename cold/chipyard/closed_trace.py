"""Unbounded traces of closed projections of the two BOOM transitions.

A wire omitted from *either* next-state cone must not become a fresh,
independently chosen input to an induction step. Start with incompatible
storage, then follow every consumer across both combinational logic and
register boundaries. The surviving fields form a closed transition.
"""

from collections import defaultdict
import json

from boom_equiv import Transition, _VAR, miter
from state_layout import plan


def closed_fields(native, reference):
    """Greatest syntactically closed subset with identical state coordinates."""
    left, right = (dict(t.signature["state"]) for t in (native, reference))
    excluded = {name for name in left.keys() | right.keys() if left.get(name) != right.get(name)}
    readers = defaultdict(list)

    def connect(expr, dest):
        for var in _VAR.findall(expr):
            if var not in sources:
                raise ValueError("unbound or forward CIRCT definition")
            src = sources[var]
            if src is not None:
                readers[src].append(dest)

    for side, model in enumerate((native, reference)):
        # Internal let identifiers are local. State paths are shared, so
        # a next-state dependency on one side invalidates both consumers.
        sources = {var: path if kind == "state" else None
                   for var, (kind, path, _) in model.inputs.items()}
        for key, expr in model.nodes.items():
            connect(expr, (side, key))
            sources[key] = (side, key)
        for path, expr in model.results.items():
            connect(expr, path)

    work = list(excluded)
    while work:
        for dest in readers.get(work.pop(), ()):
            if dest not in excluded:
                excluded.add(dest)
                work.append(dest)
    outputs = [name for name, _ in reference.signature["outputs"] if name not in excluded]
    states = [name for name in right if name not in excluded]
    return outputs, states


def _proof(native, ref, mapping, outputs, states, digests):
    if not outputs and not states:
        raise ValueError("empty closed projection")
    offsets, size = {}, 0
    widths = dict(ref.signature["state"])
    for name in reversed(states):
        offsets[name] = size
        size += widths[name]
    inputs = {name: j for j, (name, _) in enumerate(ref.signature["inputs"])}
    parts = []
    used = set()

    def bank(namespace, names, state):
        if not names:
            if state:
                used.add("q")
            return ("q" if state else "()"), "rfl"
        code, pins = miter(native, ref, mapping, names, state=state)
        parts.append(f"namespace {namespace}\n{code}end {namespace}")
        args = []
        for kind, name, bits in pins:
            if kind == "state":
                if name not in offsets or bits != widths[name]:
                    raise ValueError(f"open state dependency {name}")
                args.append(f"(BitVec.extractLsb' {offsets[name]} {bits} q)")
                used.add("q")
            else:
                args.append(f"(u {bits} {inputs[name]})")
                used.add("u")
        call = "".join(" " + arg for arg in args)
        return f"{namespace}.METHOD{call}", f"({namespace}.equal{call})"

    observe, output_eq = bank("Observe", outputs, False)
    advance, state_eq = bank("Advance", states, True)
    output_widths = dict(ref.signature["outputs"])
    obs = " × ".join(f"BitVec {output_widths[k]}" for k in outputs) or "Unit"
    params = ("(q" if "q" in used else "(_q") + " : State) "
    params += ("(u" if "u" in used else "(_u") + " : Inputs)"
    pair = f"({observe}, {advance})"
    return f"""import Std.Tactic.BVDecide
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- Input indices {json.dumps(ref.signature['inputs'])}
-- Closed state, high to low {json.dumps([(s, widths[s]) for s in states])}
namespace BoomClosedTrace
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
{chr(10).join(parts)}

abbrev State := BitVec {size}
abbrev Inputs := (width : Nat) → Nat → BitVec width
abbrev Observation := {obs}
abbrev Step := State → Inputs → Observation × State

noncomputable def native {params} : Observation × State :=
  {pair.replace("METHOD", "hw")}
noncomputable def reference {params} : Observation × State :=
  {pair.replace("METHOD", "firrtl")}

theorem transition (q : State) (u : Inputs) : native q u = reference q u :=
  Prod.ext {output_eq} {state_eq}

def run (f : Step) (q : State) : List Inputs → List Observation × State
  | [] => ([], q)
  | i :: xs =>
    let now := f q i
    let later := run f now.2 xs
    (now.1 :: later.1, later.2)

theorem runCongr (f g : Step) (h : ∀ q u, f q u = g q u)
    (q : State) (xs : List Inputs) : run f q xs = run g q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons i xs ih => rw [run, run, h, ih]

theorem trace (q : State) (xs : List Inputs) :
    run native q xs = run reference q xs :=
  runCongr native reference transition q xs
end BoomClosedTrace
"""


def prove_closed(a, hw, b, firrtl, digests, out, lean):
    """Prove equal output prefixes and terminal closed state for arbitrary lengths."""
    mapping = plan(a, b)
    native, ref = Transition(a, hw, "hw"), Transition(b, firrtl, "firrtl")
    outputs, states = closed_fields(native, ref)
    code = _proof(native, ref, mapping, outputs, states, digests)
    lean(out, "BoomClosedTrace.lean", code, module=True, export=False)
    report = {
        "digests": digests,
        "closed_outputs": outputs,
        "remaining_outputs": [name for name, _ in b["outputs"] if name not in outputs],
        "closed_state": states,
        "reference_state_count": len(b["state"]),
    }
    (out / "BoomClosedTrace.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS unbounded closed BOOM trace, {len(outputs)}/{len(b['outputs'])} outputs, "
          f"{len(states)}/{len(b['state'])} reference state fields", flush=True)
    return out / "BoomClosedTrace.lean"
