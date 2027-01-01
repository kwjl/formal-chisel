"""Joint checks for the BOOM predictor memories and their shared fetch logic."""

import re

import boom_deep
import boom_gate
import boom_wide
from boom_equiv import _VAR
from boom_frontier import _definitions_and_goal


_WIDE = 1024
_WIRE = re.compile(r"\b[xv]\d+\b")


def _pack(leaves, path="cmd"):
    """A balanced product keeps projections shallow even for all 16 columns."""
    if len(leaves) == 1:
        (expr, typ), index = leaves[0]
        return typ, expr, [f"  let z{index} := {path}"]
    mid = len(leaves) // 2
    t1, x1, y1 = _pack(leaves[:mid], path + ".1")
    t2, x2, y2 = _pack(leaves[mid:], path + ".2")
    return f"({t1} × {t2})", f"({x1}, {x2})", y1 + y2


def _bim_miter(native, ref, fields, body, pins):
    """Check the common fetch logic once for all bimodal predictor writes.

    The command contains the narrow register updates and every non-memory
    operand of each column write. Lean checks equality of those commands,
    the decomposition of both imported definitions and equality of the
    two stores for the same command and old columns.
    """
    original, statement = _definitions_and_goal(body)
    args = statement.split(" : hw")[0]
    call = "".join(f" x{i}" for i in range(len(pins)))
    widths = dict(ref.signature["state"])
    parts = [original]
    arrays = {f"x{i}": w for i, (_, n, w) in enumerate(pins) if n in fields and w >= _WIDE}
    memargs = "".join(f" ({k} : BitVec {w})" for k, w in arrays.items())
    memcall = "".join(f" {k}" for k in arrays)
    size = sum(widths[n] for n in fields)

    for model, label in ((native, "hw"), (ref, "firrtl")):
        text = original[original.index(f"noncomputable def {label} "):].splitlines()
        rows = []
        for row in text[1:]:
            if not row.startswith("  let "):
                break
            rows.append(row)
        result = text[len(rows) + 1].strip()
        types = dict(zip(model.nodes, model.signature["let_widths"], strict=True))
        types.update((f"x{i}", w) for i, (_, _, w) in enumerate(pins))
        leaves = {}
        # Clearing all lanes together makes CIRCT name intermediate masked
        # writes. Move their whole dependency chain into Store, keeping
        # one let per node so later lanes share the prior array version.
        # Commands should never have to bit-blast those 2048-bit writes.
        memory = {}
        if "fcStart" in widths:
            plain = []
            for row in rows:
                key, expr = row[6:].split(" := ", 1)
                if any(x in arrays or x in memory for x in _WIRE.findall(expr)):
                    memory[key] = expr
                else:
                    plain.append(row)
            rows = plain
        writes = {}

        def operand(expr, typ):
            return f"z{leaves.setdefault((expr, typ), len(leaves))}"

        def wire(m):
            key = m[0]
            if key in arrays:
                return key
            if key in memory:
                if key not in writes:
                    writes[key] = _WIRE.sub(wire, memory[key])
                return key
            typ = "Bool" if not types[key] else f"BitVec {types[key]}"
            return operand(key, typ)

        # Follow the balanced result packing in boom_equiv.miter. Stop
        # immediately at a subtree containing only ordinary registers.
        def split(names, term):
            if all(widths[n] < _WIDE for n in names):
                return operand(term, f"BitVec {sum(widths[n] for n in names)}")
            if len(names) == 1:
                return _WIRE.sub(wire, term)
            mid = len(names) // 2
            depth = 0
            for i, c in enumerate(term):
                depth += (c == '(') - (c == ')')
                if depth == 1 and term.startswith(' ++ ', i):
                    left = split(names[:mid], term[1:i])
                    right = split(names[mid:], term[i + 4:-1])
                    return f"({left} ++ {right})"
            raise ValueError("unexpected predictor result concatenation")

        store = split(fields, result)
        typ, cmd, lets = _pack(list(leaves.items()))
        lets.extend(f"  let {key} := {expr}" for key, expr in writes.items())
        header = text[0].rsplit(" : ", 1)[0].replace(f"def {label} ", f"def {label}Cmd ")
        active = set(_WIRE.findall("\n".join(rows) + cmd))
        header = _WIRE.sub(lambda m: m[0] if m[0] in active else "_" + m[0], header)
        parts.append(f"""{header} : {typ} :=
{chr(10).join(rows)}
  {cmd}
noncomputable def {label}Store{memargs} (cmd : {typ}) : BitVec {size} :=
{chr(10).join(lets)}
  {store}
""")
    parts.append(f"""theorem commands{args} : hwCmd{call} = firrtlCmd{call} := by
  simp only [hwCmd, firrtlCmd, Prod.mk.injEq]
  all_goals bv_decide (maxSteps := 200000) (timeout := 60) -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
theorem equal{statement} := by
  change hwStore{memcall} (hwCmd{call}) = firrtlStore{memcall} (firrtlCmd{call})
  rw [commands]
  rfl
""")
    return "\n".join(parts)


def _shared(model, name):
    """Collect high-fan-in updates sharing the same fetch address logic.

    The 128-input threshold is a batching heuristic only. Every generated
    equality retains all its input operands regardless of grouping.
    """
    live = set()
    todo = list(_VAR.findall(model.results[name]))
    pins = 0
    while todo:
        key = todo.pop()
        if key in live:
            continue
        live.add(key)
        if key in model.nodes:
            todo.extend(_VAR.findall(model.nodes[key]))
        else:
            pins += 1
            if pins > 128:
                return True
    return False


def _prepare(native, ref, mapping, names, digests):
    widths = dict(ref.signature["state"])

    def group_by(name):
        if not name.startswith("frontend.bpd."):
            raise ValueError(f"not a predictor state field: {name}")
        if widths[name] >= _WIDE:
            return "Shared" if ".bim." in name else "RAM_" + name
        if _shared(native, name) or _shared(ref, name):
            return "Shared"
        path = name.split(".")
        group = path[3] if len(path) > 3 else "bim"
        if group == "loop":
            return path[2] + group + ("A" if path[4] in ("columns_0", "columns_1") else "B")
        return group

    def factor(group, fields, body, pins):
        if group == "Shared":
            return _bim_miter(native, ref, fields, body, pins)
        if group.startswith("RAM_"):
            return boom_wide._ram_miter(native, ref, fields[0], body, pins)
        if group in ("bim", "btb", "tage"):
            return boom_wide.read_miter(body, pins)
        return body

    banks = boom_deep._prepare_banks(native, ref, mapping, names, digests,
                                     group_by, "BoomReadBankBpd", factor)
    if "commands" not in mapping:
        return banks

    def certify(fields, code):
        if len(fields) == 1 and fields[0] in mapping["commands"]:
            return _kernel_writes(code)
        if group_by(fields[0]) in ("tage", "Shared") and boom_gate.enabled(mapping, digests):
            return _swept_update(code, bim=group_by(fields[0]) == "Shared")
        if group_by(fields[0]) in ("bim", "btb", "ubtb"):
            return _kernel_predictor(code)
        return code

    return [(name, fields, pins, certify(fields, code)) for name, fields, pins, code in banks]


def _kernel_writes(code):
    """Change only how Lean proves the original equality of a RAM packet."""
    if "bv_decide" not in code:
        return code
    old, goal = _definitions_and_goal(code)
    strategy = """  all_goals simp (disch := decide) only [
    BitVec.cast_eq, BoomNormalize.flipped, BoomNormalize.oneEq,
    BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_eq_self, BoomNormalize.maskR, BoomNormalize.joinTag,
    BoomNormalize.join, BoomNormalize.foldWord, BoomNormalize.foldBit,
    BoomNormalize.mask, BoomNormalize.cmp, Bool.or_assoc, Bool.and_assoc,
    Bool.xor_assoc, BitVec.xor_assoc, BitVec.and_assoc, BitVec.or_assoc,
    BitVec.add_assoc, BitVec.mul_assoc]"""
    result, count = re.subn(r"^  all_goals bv_decide .*", strategy, code, flags=re.M)
    if count != 1 or _definitions_and_goal(result) != (old, goal):
        raise ValueError("unexpected predictor packet proof")
    return "import BoomNormalize\n" + result


def _kernel_predictor(code):
    """Normalize the original transition or its factored row proof."""
    if "bv_decide" not in code:
        return code
    strategy = """  all_goals try simp only [
    BoomNormalize.splitTag, BoomNormalize.prefixMask, BoomNormalize.align40, BoomNormalize.cmp,
    BoomNormalize.firstWay, BoomNormalize.secondWay, BoomNormalize.tagWay,
    BoomNormalize.bitWay, BoomNormalize.oneEq, BoomNormalize.mask, BoomNormalize.chooseJump,
    BoomNormalize.chooseBranch, BoomNormalize.skipFalse, BoomNormalize.split4,
    BoomNormalize.holdWay, BoomNormalize.counterWay, BoomNormalize.shiftGate,
    BoomNormalize.shiftSeed, BoomCacheNormalize.resetChoice]
  all_goals try simp only [
    BoomNormalize.flipped, Bool.cond_true, Bool.cond_false, Bool.true_and, Bool.and_false,
    Bool.or_true, Bool.xor_self, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]
  all_goals try unfold BoomNormalize.prefix8
  all_goals simp (config := {maxSteps := 800000}) (disch := decide) only [
    BoomCacheNormalize.pick, BoomCacheNormalize.flatten,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, BitVec.extractLsb'_zero, Bool.cond_true, Bool.cond_not,
    Bool.not_false, Bool.not_or, Bool.not_and, Bool.not_not, Bool.xor_true, Bool.true_xor, bne,
    Bool.or_assoc, Bool.and_assoc, BitVec.getLsbD_ofBool, Bool.true_and, decide_true]
  all_goals try simp (config := {maxSteps := 800000}) (disch := decide) only [
    BoomNormalize.bitPick, BoomNormalize.read2, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    if_pos, if_neg, decide_eq_true, Bool.true_and]"""
    return "import BoomNormalize\nimport BoomCacheNormalize\n" + _predictor_proof(code, strategy)


def _predictor_proof(code, strategy):
    # rowsEqual occurs before the final theorem. Keep both statements
    # and the original pair of circuits byte-for-byte.
    before, goal = _definitions_and_goal(code)
    tactic = r"^  all_goals bv_decide .*"
    result, count = re.subn(tactic, strategy, code, flags=re.M)
    if count != 1 or _definitions_and_goal(result) != (re.sub(tactic, strategy, before, flags=re.M), goal):
        raise ValueError("unexpected predictor proof")
    return result


def _swept_update(code, *, bim=False):
    """Normalize branch masks and PC alignment before replaying the gate proof."""
    if "bv_decide" not in code:
        return code
    strategy = (
        "  all_goals try simp only [BoomNormalize.splitTag, BoomNormalize.flipped, "
        "BoomNormalize.align40, BoomNormalize.cmp, BoomNormalize.oneEq, BoomNormalize.mask, "
        "BoomNormalize.split4, BoomNormalize.prefixMask]\n"
        "  all_goals try unfold BoomNormalize.prefix8\n"
        "  all_goals try dsimp only\n"
    )
    if bim:
        strategy += "  all_goals try simp only [BoomNormalize.bimPacket]\n  all_goals gate_resolve"
    else:
        strategy += "  all_goals gate_sweep"
    result = _predictor_proof(code, strategy)
    result = result.replace("maxHeartbeats 32000000", "maxHeartbeats 100000000")
    helper = "GateResolve" if bim else "GateSweep"
    return f"import BoomNormalize\nimport {helper}\n" + result
