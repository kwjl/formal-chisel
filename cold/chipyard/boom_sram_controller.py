"""Cut the checked SRAM definitions at the actual CIRCT instance ports.

Keep register and read logic in the enclosing graph. At an array result
emit the ordered write packet instead of the parallel-clear equation.
The packet occupies the old array's slot only between controller evaluation
and the RAM step. Its low bits contain the first port's enable, row, data.
"""
from collections import defaultdict
import re

from boom_sram import parse
from state_layout import project


def instances(model, sources):
    state = dict(model.signature["state"])
    reset = "i" + str(model.signature["inputs"].index(["reset", 1]))
    tables = {f[:-3]: parse(s.decode()) for f, s in sources.items()
              if b"Memory <= '{default:'0}" in s}
    ports = defaultdict(dict)
    modules = {}
    for path, module, name, width, term in model.signature["memory_inputs"]:
        key = path + "Memory"
        if name in ports[key] or modules.setdefault(key, module) != module:
            raise ValueError("ambiguous CIRCT memory input")
        ports[key][name] = width, term
    if set(ports) != {k for k in state if k.endswith(".Memory")} or set(modules.values()) != set(tables):
        raise ValueError("incomplete SRAM hierarchy")
    for key, pins in ports.items():
        m = tables[modules[key]]
        if state[key] != m.depth * m.width or pins.get("fcClear") != (1, reset):
            raise ValueError(f"unexpected SRAM width or reset for {key}")
    return {key: (modules[key], tables[modules[key]], p) for key, p in ports.items()}


def _packet(m, pins, narrow, layout):
    """Decode the restricted write grammar against typed child ports."""
    def signal(name, expected):
        if name not in pins:
            raise ValueError(f"missing memory connection {name}")
        width, term = pins[name]
        if width != expected:
            raise ValueError(f"unexpected width for {name}")
        return term

    reset = signal("fcClear", 1)
    addr_width = (m.depth - 1).bit_length()
    bits = 1 + addr_width + narrow.lane_bits
    parts = []
    for guard, addr, _, data, lane in m.writes:
        tests = []
        for atom in guard.split(" & "):
            match = re.fullmatch(r"(\w+)(?:\[(\d+)\])?", atom)
            if not match:
                raise ValueError(f"unsupported memory enable {atom}")
            wire, bit = match.groups()
            if bit is not None and int(bit) != lane:
                raise ValueError("incorrect mask lane")
            enable = signal(wire, m.lanes if bit is not None else 1)
            tests.append(f"(BitVec.getLsbD {enable} {bit or 0})")
        row = signal(addr, addr_width)
        wire, _, sel = data.partition("[")
        value = signal(wire, m.width)
        if sel:
            low = lane * m.lane_bits
            expected = f"{low}]" if m.lane_bits == 1 else f"{low + m.lane_bits - 1}:{low}]"
            if sel != expected:
                raise ValueError("unexpected store data slice")
            value = f"(BitVec.extractLsb' {low} {m.lane_bits} {value})"
        elif m.lanes != 1:
            raise ValueError("masked write lacks data slice")
        if layout:
            if m.lanes != 1 or m.width != layout["native"] or narrow.width != layout["reference"]:
                raise ValueError("unexpected projection on masked store")
            value = project(dict(layout, rows=1), value)
        parts.append(f"(bif {' && '.join(tests)} then ({value} ++ {row} ++ (BitVec.ofNat 1 1)) "
                     f"else (BitVec.ofNat {bits} 0))")
    width = narrow.depth * narrow.width
    if len(parts) * bits > width:
        raise ValueError("write packet exceeds memory slot")
    bundle = " ++ ".join(reversed(parts))
    return f"(bif (BitVec.getLsbD {reset} 0) then (BitVec.ofNat {width} 0) else (BitVec.setWidth {width} ({bundle})))"


def connect(native, ref, mapping, sources):
    left, right = [instances(t, s) for t, s in zip((native, ref), sources, strict=True)]
    for key, (_, b, bp) in right.items():
        _, a, ap = left[key]
        if (a.depth, a.lanes, a.writes) != (b.depth, b.lanes, b.writes):
            raise ValueError(f"mismatched memory commands for {key}")
        native.results[key] = _packet(a, ap, b, mapping["memories"].get(key))
        ref.results[key] = _packet(b, bp, b, None)
    mapping["commands"] = right
    mapping["instances"] = []

    def table(files):
        return [f[:-3] for f, s in files.items() if b"Memory <= '{default:'0}" in s]

    hw_table, ref_table = map(table, sources)
    for key in sorted(right):
        mapping["instances"].append((key, hw_table.index(left[key][0]), ref_table.index(right[key][0])))
    return left, right


def wiring(mapping, widths, layers):
    """Generate both directions of the SRAM/packed register connection.

    The same bit offsets select the packet and replace it with a masked
    memory snapshot before the next controller edge. Keep ordinary state
    between, above and below the array slots, including mixed banks.
    """
    from boom_upstream import _tree
    instances = mapping["instances"]
    indices = {name: j for j, (name, _, _) in enumerate(instances)}
    if len(indices) != len(instances):
        raise ValueError("duplicate SRAM instance")
    geometry, checks, commands = [], [], {}
    for j, (key, a, b) in enumerate(instances):
        _, m, _ = mapping["commands"][key]
        if widths[key] != m.depth * m.width:
            raise ValueError("unexpected SRAM slot width")
        geometry.append(f"-- {key}\ndef ramShape{j} : Shape := ⟨{m.depth}, "
                        f"{(m.depth-1).bit_length()}, {m.lanes}, {m.lane_bits}, "
                        f"{[w[-1] for w in m.writes]}⟩")
        checks.append(f"(ramShape{j}, {a}, {b})")

    def splice(fields, word):
        if indices.keys().isdisjoint(fields):
            return word
        start = pos = 0
        chunks = []

        def gap():
            if start < pos:
                chunks.append(f"(BitVec.extractLsb' {start} {pos-start} {word})")

        for n in reversed(fields):
            if n in indices:
                j = indices[n]
                if j in commands:
                    raise ValueError("multiple writers for one SRAM slot")
                gap()
                commands[j] = f"(fun q : State => (BitVec.extractLsb' {pos} {widths[n]} {word}).toNat)"
                chunks.append(f"(ramShape{j}.pack (s {j}))")
                start = pos + widths[n]
            pos += widths[n]
        gap()
        return _tree(list(reversed(chunks)), "({} ++ {})")

    def build(layer, word, balanced):
        if not layer:
            raise ValueError("empty controller layer")
        if len(layer) == 1:
            return splice(layer[0][0], word)
        mid = len(layer) // 2 if balanced else 1
        return "(" + build(layer[:mid], word+".1", balanced) + ", " + build(layer[mid:], word+".2", balanced) + ")"

    pieces = [build(layer, root, j == 3) for j, (root, layer) in enumerate(zip(
        ("q.1.1", "q.1.2", "q.2.1", "q.2.2"), layers, strict=True))]
    if len(commands) != len(indices):
        raise ValueError("missing physical SRAM command")
    size = len(instances)
    slots = ",\n  ".join(f"(ramShape{j}, {commands[j]})" for j in range(size))
    return f"""
open BoomSRAM
abbrev Index := Fin {size}
{chr(10).join(geometry)}

def attachments : List (Shape × Nat × Nat) := [
  {', '.join(checks)}]

def attached (x : Shape × Nat × Nat) : Bool :=
  match BoomSRAM.hw[x.2.1]?, BoomSRAM.firrtl[x.2.2]? with
  | some a, some b => x.1.check a b
  | _, _ => false

theorem checkedPorts : attachments.all attached = true := by decide

def slots : Vector (Shape × (State → Nat)) {size} := ⟨#[
  {slots}], rfl⟩

def materialize (q : State) (s : Index → Words) : State :=
  (({pieces[0]}, {pieces[1]}), {pieces[2]}, {pieces[3]})
"""
