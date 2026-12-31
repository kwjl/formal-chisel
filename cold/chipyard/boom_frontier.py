"""Compare the third layer of state behind all 58 BoomTile outputs.

Field names select solver batches only. Each batch uses the complete
combinational fan-in on both sides, including the actual synchronous RAM
updates. The projection is applied to both stored and updated words.
"""

from collections import defaultdict
import json
import re

from boom_equiv import miter


def _group(name):
    """Share decode and address logic within manageable bit-vector problems."""
    path, _, field = name.rpartition(".")
    if (path in ("core.dec_brmask_logic", "core.rename_stage", "core.fp_rename_stage")
            or (path == "core" and field.startswith("dec"))
            or (path == "frontend.fb" and not field.startswith("fb_uop_ram"))):
        return "Decode"
    if path == "frontend.fb":
        return "Fetch"
    if path.startswith("frontend.") or path in ("frontend", "ptw"):
        return "Translation"
    if path == "core.rob.rob_compact_uop_mem_ext" and field == "Memory":
        return "RobRam"
    if path == "core.rob" and "fflags" in field:
        return "Flags"
    if path.startswith("core.rob"):
        return "Rob"
    if path.startswith("core.alu_iss_unit") or path in ("core.unq_iss_unit", "core.mem_iss_unit"):
        return "Issue"
    if path.startswith("core.alu_exe_unit") or path == "core.unique_exe_unit_0":
        return "Execute"
    if "freelist" in path:
        return "Free"
    if path.startswith("core"):
        return "Core"
    if path.startswith(("buffer", "dcache.mshrs.")):
        return "Miss"
    if path.startswith("dcache"):
        return "Cache"
    if path == "lsu.stq_execute_queue.ram_ext":
        return "StoreRam"
    if path == "lsu":
        if field.startswith(("ldq_uop", "stq_uop")):
            return "Uops"
        if field.startswith(("stq_addr", "ldq_addr")):
            return "Address"
        if field.startswith("ldq_executed_"):
            # Each bit fans out across the same large address comparison.
            # Bound the repeated bit-blast cost in one Lean process.
            return f"Executed{int(field.rsplit('_', 1)[1]) // 6}"
        if field.startswith("ldq_"):
            return "LoadQueue"
        if field.startswith("stq_"):
            return "StoreQueue"
        return "Lsu"
    if path.startswith("lsu."):
        return "Store"
    return path


def _definitions_and_goal(body):
    """Only the proof script may change, never the imported definitions or goal."""
    original, sep, theorem = body.partition("theorem equal")
    statement, proof, _ = theorem.partition(" := by")
    if not sep or not proof or " : hw" not in statement or " = firrtl" not in statement:
        raise ValueError("missing original transition miter")
    return original, statement


def _ram_miter(native, ref, name, body, pins, *, split_commands=None):
    """Prove the original RAM miter by congruence of the imported update.

    Dynamic shifts for three partial writes to 2,880 bits are expensive to
    bit-blast. Separate the controls, address and payload from the old RAM
    value. Lean checks the split against both untouched definitions by
    reduction and the common write function by definitional equality.
    """
    word = next(i for i, (_, path, _) in enumerate(pins) if path == name)
    memory = f"x{word}"
    wires = re.compile(r"\b[vx]\d+\b")

    def split(model, label):
        typed = dict(zip(model.nodes, model.signature["let_widths"], strict=True))
        typed.update((f"x{i}", w) for i, (_, _, w) in enumerate(pins))
        start = body.index(f"noncomputable def {label} ")
        _, *rows = body[start:].splitlines()
        dependent = {memory}
        control, writes, leaves = [], [], {}

        def cmd_wire(match):
            key = match[0]
            if key in dependent:
                return key
            i = leaves.setdefault(key, len(leaves))
            return f"z{i}"

        def command(term):
            if split_commands:
                term = split_commands(term, typed, dependent, control)
            return wires.sub(cmd_wire, term)

        for row in rows:
            if not row.startswith("  let "):
                writes.append(command(row))
                break
            key, term = row.removeprefix("  let ").split(" := ", 1)
            if dependent.intersection(wires.findall(term)):
                dependent.add(key)
                writes.append(f"  let {key} := " + command(term))
            else:
                control.append(row)
        types = ["Bool" if typed[v] == 0 else f"BitVec {typed[v]}" for v in leaves]
        control.append("  (" + ", ".join(leaves) + ")")
        logic = "\n".join(control)
        used = set(wires.findall(logic))
        binders = "".join(
            f" ({'_' if f'x{i}' not in used else ''}x{i} : BitVec {w})"
            for i, (_, _, w) in enumerate(pins)
        )
        return logic, binders, writes, types

    original, statement = _definitions_and_goal(body)
    args = statement.split(" : hw")[0]
    call = "".join(f" x{i}" for i in range(len(pins)))
    size = pins[word][2]
    parts = [original]
    typ = None
    for model, label in ((native, "hw"), (ref, "firrtl")):
        logic, binders, writes, types = split(model, label)
        expected = " × ".join(types)
        if typ is not None and typ != expected:
            raise ValueError("unequal RAM command types")
        typ = expected
        let = "  let (" + ", ".join(f"z{i}" for i in range(len(types))) + ") := cmd"
        parts.append(f"""noncomputable def {label}Cmd{binders} : {typ} :=
{logic}
noncomputable def {label}Store ({memory} : BitVec {size}) (cmd : {typ}) : BitVec {size} :=
{let}
{chr(10).join(writes)}
""")
    parts.append(f"""theorem commands{args} : hwCmd{call} = firrtlCmd{call} := by
  simp only [hwCmd, firrtlCmd, Prod.mk.injEq]
  bv_decide (maxSteps := 200000) (timeout := 60) -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
theorem equal{statement} := by
  change hwStore {memory} (hwCmd{call}) = firrtlStore {memory} (firrtlCmd{call})
  rw [commands]
  rfl
""")
    return "\n".join(parts)


def _alu_miter(body, pins):
    """Prove the repeated ALU expression once, then compose it into bypass.

    The expression search only proposes a split. Lean must reduce both
    recomposed functions to the original terms before rewriting anything.
    """
    original, statement = _definitions_and_goal(body)
    variables = re.compile(r"\b[vx]\d+\b")

    def bind(keys, prefix):
        return "".join(f" ({prefix}{i} : BitVec {pins[int(k[1:])][2]})" for i, k in enumerate(keys))

    def split(side):
        defs = {}
        rows = original[original.index(f"noncomputable def {side} "):].splitlines()
        result_type = rows[0].rsplit(" : ", 1)[1]
        for row in rows[1:]:
            if not row.startswith("  let "):
                result = row
                break
            name, term = row.removeprefix("  let ").split(" := ", 1)
            defs[name] = term
        roots = [n for n, term in defs.items()
                 if term.startswith("bif v") and "(bif (BitVec.getLsbD x" in term and "BitVec.replicate 32" in term]

        def trace(expr, stop):
            live = set(variables.findall(expr))
            terms = [expr]
            for name, term in reversed(defs.items()):
                if name in live and name not in stop:
                    live.remove(name)
                    live.update(variables.findall(term))
                    terms.append(f"  let {name} := {term}")
            return tuple(sorted(live)), "\n".join(reversed(terms))

        lanes = sorted((trace("  " + root, set()), root) for root in roots)
        if len(lanes) != 3:
            raise ValueError("expected three ALU lanes")

        def local_name(key):
            return pins[int(key[1:])][1].rsplit(".", 1)[-1]

        uses = [tuple(sorted(keys, key=local_name)) for (keys, _), _ in lanes]
        shift = {key: f"p{i}" for i, key in enumerate(uses[0])}
        lane = variables.sub(lambda m: shift.get(m[0], m[0]), lanes[0][0][1])
        links = {root: f"u{i}" for i, (_, root) in enumerate(lanes)}
        active, after = trace(result, links)
        after = variables.sub(lambda m: links.get(m[0], m[0]), after)
        return uses, lane, tuple(k for k in active if k.startswith("x")), after, result_type

    uses, left, post_inputs, lhs, size = split("hw")
    ref_uses, right, other, rhs, ref_size = split("firrtl")
    if uses != ref_uses or post_inputs != other or size != ref_size:
        raise ValueError("ALU lane interfaces differ")
    args = bind(uses[0], "p")
    call = "".join(f" p{i}" for i in range(len(uses[0])))
    pins_args = "".join(f" ({k} : BitVec {pins[int(k[1:])][2]})" for k in post_inputs)
    after_args = pins_args + " (u0 u1 u2 : BitVec 64)"
    passed = "".join(" " + k for k in post_inputs)
    after_call = passed + " u0 u1 u2"
    parts = [original]

    def side(label):
        return label + "After" + passed + "".join(f" ({label}Lane {' '.join(keys)})" for keys in uses)

    for label, expr, post in (("hw", left, lhs), ("firrtl", right, rhs)):
        parts.append(f"""noncomputable def {label}Lane{args} : BitVec 64 :=
{expr}
noncomputable def {label}After{after_args} : {size}
{post}
""")
    check = 'bv_decide (maxSteps := 200000) (timeout := 60) -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst'
    parts.append(f"""theorem lane_eq{args} : hwLane{call} = firrtlLane{call} := by
  dsimp only [hwLane, firrtlLane]
  {check}
theorem after_eq{after_args} : hwAfter{after_call} = firrtlAfter{after_call} := by
  dsimp only [hwAfter, firrtlAfter]
  {check}
theorem equal{statement} := by
  change {side('hw')} = {side('firrtl')}
  simp only [lane_eq, after_eq]
""")
    return "\n".join(parts)


def _prepare(native, ref, mapping, names, digests):
    widths = dict(ref.signature["state"])
    groups = defaultdict(list)
    for field in sorted(names):
        if field not in widths or field not in native.results:
            raise ValueError(f"unmatched state at BOOM frontier {field}")
        groups[_group(field)].append(field)
    modules = []
    for i, (group, fields) in enumerate(groups.items()):
        body, pins = miter(native, ref, mapping, fields, state=True, large=True)
        if group == "RobRam" and fields[0] not in mapping.get("commands", {}):
            memory, = fields
            body = _ram_miter(native, ref, memory, body, pins)
        elif group == "Execute":
            body = _alu_miter(body, pins)
        name = f"BoomReadBankFront{i}"
        code = f"""import Std.Tactic.BVDecide
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
namespace {name}
set_option maxRecDepth 180000
set_option maxHeartbeats 32000000
{body}
end {name}
"""
        modules.append((name, fields, pins, code))
    return modules
