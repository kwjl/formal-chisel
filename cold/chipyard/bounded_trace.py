"""Compare complete TileLink output prefixes of two imported BOOM transitions.

Layer zero is the external observation. Each subsequent layer computes every
register read by its predecessor, packed in the predecessor's argument order.
Only the initial values and true external inputs are universally quantified.
"""

import json

from boom_equiv import Transition, miter
from state_layout import plan


def _layer(index, code, pins, inputs, states, terminal):
    parts = [f"namespace Layer{index}\n{code}"]
    # The packed successor is high-to-low, like miter(..., state=True).
    offsets, size = {}, 0
    for kind, name, bits in reversed(pins):
        if kind == "state":
            offsets[name] = size
            size += bits

    for source in ("initial",) if terminal else ("initial", "packed"):
        args = []
        used = set()
        for kind, name, bits in pins:
            if kind == "inputs":
                args.append(f"(u {bits} {inputs[name]})")
                used.add("u")
            elif source == "initial":
                args.append(f"(x {bits} {states[name]})")
                used.add("x")
            else:
                args.append(f"(BitVec.extractLsb' {offsets[name]} {bits} x)")
                used.add("x")
        call = "".join(" " + arg for arg in args)
        xtype = "Valuation" if source == "initial" else f"BitVec {size}"
        binders = f"({'x' if 'x' in used else '_x'} : {xtype}) ({'u' if 'u' in used else '_u'} : Valuation)"
        parts.append(f"""
noncomputable def {source}HW {binders} := hw{call}
noncomputable def {source}Ref {binders} := firrtl{call}
theorem {source}_equal : {source}HW = {source}Ref := by
  funext x u
  exact equal{call}
""")
    parts.append(f"end Layer{index}\n")
    return "\n".join(parts)


def _prefix(native, ref, mapping, names, depth, digests, indices):
    inputs = {name: i for i, (name, _) in enumerate(native.signature["inputs"])}
    states = {}
    layers, widths, rules = [], [], []
    for i in range(depth + 1):
        code, pins = miter(native, ref, mapping, names, state=i > 0)
        names = []
        for kind, path, _ in pins:
            if kind != "state":
                continue
            states[path] = indices[path]
            names.append(path)
        if i < depth and (not names or any(k in mapping["memories"] for k in names)):
            # The terminal miter takes the entire native word and applies
            # the checked projection on the reference side. Earlier layers
            # require equal packed words on both sides of each boundary.
            raise ValueError("cannot feed a projected or absent bank to a wider miter")
        layers.append(_layer(i, code, pins, inputs, states, i == depth))
        widths.append(len(names))
        rules.append(f"Layer{i}.initial_equal")
        if i < depth:
            rules.append(f"Layer{i}.packed_equal")

    # Share one initial state and one stream across every time in the
    # output tuple. No per-cycle register valuations appear in the trace.
    observations = []
    for edge in range(depth + 1):
        term = f"Layer{edge}.initialMETHOD q (u 0)"
        for i in reversed(range(edge)):
            term = f"Layer{i}.packedMETHOD ({term}) (u {edge-i})"
        observations.append(term)
    prefix = "(\n    " + ",\n    ".join(observations) + ")"
    code = f"""import Std.Tactic.BVDecide
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- Input indices {json.dumps(inputs, sort_keys=True)}
-- Initial state indices {json.dumps(states, sort_keys=True)}
namespace BoomTileLink
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

abbrev Valuation := (width : Nat) → Nat → BitVec width
{chr(10).join(layers)}

noncomputable def native (q : Valuation) (u : Nat → Valuation) :=
  {prefix.replace('METHOD', 'HW')}
noncomputable def reference (q : Valuation) (u : Nat → Valuation) :=
  {prefix.replace('METHOD', 'Ref')}

theorem trace (q : Valuation) (u : Nat → Valuation) :
    native q u = reference q u := by
  unfold native reference
  rw [{', '.join(rules)}]
end BoomTileLink
"""
    return code, widths


def prove_tilelink(a, hw, b, firrtl, digests, out, lean):
    mapping = plan(a, b)
    native, ref = Transition(a, hw, "hw"), Transition(b, firrtl, "firrtl")
    names = [k for k, _ in b["outputs"] if k.startswith("auto_buffer_")]
    if not names:
        raise ValueError("missing TileLink outputs")
    indices = {name: j for j, (name, _) in enumerate(a["state"])}

    def check(fields, depth, filename):
        code, widths = _prefix(native, ref, mapping, fields, depth, digests, indices)
        lean(out, filename, code, module=True, export=False)
        print(f"PASS {len(fields)} TileLink outputs at edges 0..{depth}, "
              f"state supports {widths}", flush=True)

    check(names, 2, "BoomTileLink.lean")
    # One more edge for B, C and E. A needs a much larger MSHR
    # miter and D crosses a projected RAM at an intermediate edge.
    deeper = [k for k in names if k.startswith(
        ("auto_buffer_out_b_", "auto_buffer_out_c_", "auto_buffer_out_e_"))]
    if deeper:
        check(deeper, 3, "BoomTileLinkBCE.lean")
    return out / "BoomTileLink.lean"
