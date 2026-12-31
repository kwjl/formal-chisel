"""Compare the remaining cache, page walker and load/store transitions."""

import re

from boom_deep import _prepare_banks
from boom_frontier import _definitions_and_goal, _ram_miter


def _group(name):
    """Separate dynamic RAM writes from banked register updates."""
    path, _, field = name.rpartition(".")
    if path.startswith("dcache.data.") and field == "Memory":
        return "Data_" + name
    if path.startswith("dcache.mshrs"):
        if field in ("mem", "Memory"):
            return name
        if field.startswith("lb_"):
            return "LineBuffer" + field.split("_")[1]
        if path.endswith(".rpq.main"):
            return path
        return "MSHR"
    if path.startswith("lsu"):
        if field.startswith(("stq_", "ldq_")):
            return field[:3]
        return "LSU"
    if path.startswith("ptw"):
        return "PTW"
    if path.startswith("dcache"):
        return "DCache"
    raise ValueError(f"unexpected BOOM cache state {name}")


def _payload(term, typed, dependent, control):
    """Name the shared 128-bit row mux in the two masked 64-bit writes.

    The native import already has a let for the payload. The reference
    inlines it under both extracts. Lift only a whole independent mux, so
    the RAM command theorem compares the complete payload, not every wire
    inside the mux. Lean checks unfolding back to the original stores.
    """
    match = re.search(r"\(BitVec.extractLsb' (?:0|64) 64 (\(bif )", term)
    if not match:
        return term
    start = match.start(1)
    depth = 0
    for end in range(start, len(term)):
        depth += (term[end] == "(") - (term[end] == ")")
        if not depth:
            break
    else:
        raise ValueError("unclosed data array payload")
    mux = term[start:end + 1]
    if dependent.intersection(re.findall(r"\b[vx]\d+\b", mux)):
        return term
    for row in control:
        key, value = row.removeprefix("  let ").split(" := ", 1)
        if value == mux:
            return term.replace(mux, key)
    key = f"v{1000000000 + len(control)}"
    if key in typed:
        raise ValueError("data array payload name collision")
    typed[key] = 128
    control.append(f"  let {key} := {mux}")
    return term.replace(mux, key)


def _data_miter(native, ref, memory, body, pins):
    """Order command operands by their use in the final lane mux.

    The reset-enabled FIRRTL export names the clearing mux immediately
    before the result. The native export inlines it. Inline the terminal
    mux for factoring only, so both commands visit the outer enable first.
    Lean still checks reduction against the original imported definitions.
    """
    widths = dict(ref.signature["state"])
    if "fcStart" not in widths:
        return _ram_miter(native, ref, memory, body, pins, split_commands=_payload)

    def inline(match):
        key, expr, result = match.groups()
        return re.sub(rf"\b{key}\b", f"({expr})", result)

    normalized = re.sub(
        rf"^  let (v\d+) := (bif .+ else \(BitVec.ofNat {widths[memory]} 0x0\))\n(  \(bif .+)$",
        inline, body, flags=re.M)
    proof = _ram_miter(native, ref, memory, normalized, pins, split_commands=_payload)
    if normalized == body:
        return proof
    original, _ = _definitions_and_goal(body)
    changed, _ = _definitions_and_goal(normalized)
    return original + proof.removeprefix(changed)


def _prepare(native, ref, mapping, names, digests):
    def factor(group, fields, body, pins):
        if group.startswith("Data_"):
            memory, = fields
            return _data_miter(native, ref, memory, body, pins)
        if group.endswith((".sdq_ext.mem", ".sdq_ext.Memory")):
            memory, = fields
            return _ram_miter(native, ref, memory, body, pins)
        return body

    banks = _prepare_banks(native, ref, mapping, names, digests, _group,
                           "BoomReadBankCache", factor=factor)
    if "commands" not in mapping:
        return banks

    def certify(fields, code):
        if len(fields) == 1 and fields[0] in mapping["commands"]:
            return _kernel_writes(code)
        group = _group(fields[0])
        if group.startswith("LineBuffer") or group.endswith(".rpq.main") or group in ("ldq", "stq", "PTW"):
            return _kernel_registers(code)
        return code

    return [(name, fields, pins, certify(fields, code)) for name, fields, pins, code in banks]


def _kernel_writes(code):
    """Keep both generated circuits and the original theorem statement intact."""
    strategy = """  all_goals simp (disch := decide) only [
    BoomCacheNormalize.selectOr, BoomCacheNormalize.projectFields, BoomCacheNormalize.priority,
    BoomCacheNormalize.dedup, BoomCacheNormalize.absorbed, BoomCacheNormalize.join,
    Bool.cond_self, Bool.cond_not, decide_true, Bool.or_self, Bool.and_self,
    Bool.not_or, Bool.not_and, Bool.not_not, Bool.xor_true, Bool.true_xor, bne,
    Bool.or_assoc, Bool.and_assoc, BitVec.getLsbD_ofBool, Bool.true_and, Bool.cond_true,
    BitVec.xor_assoc, BitVec.and_assoc, BitVec.or_assoc, BitVec.add_assoc, BitVec.mul_assoc]"""
    return _prove(code, strategy)


def _kernel_registers(code):
    """Normalize enable priority first, then align projections and Boolean polarity."""
    strategy = """  all_goals try simp only [
    BoomCacheNormalize.resetChoice, BoomCacheNormalize.resetPos, BoomCacheNormalize.resetBool,
    BoomCacheNormalize.resetGuard, BoomCacheNormalize.resetPort3, BoomCacheNormalize.hold,
    BoomCacheNormalize.grant, BoomCacheNormalize.resetPort3Bit, BoomCacheNormalize.resetPort4]
  all_goals simp (disch := decide) only [
    BoomCacheNormalize.factorDisj, BoomCacheNormalize.factorConj, BoomCacheNormalize.nestedFalse,
    BoomCacheNormalize.selectOr, BoomCacheNormalize.dedup, BoomCacheNormalize.absorbed,
    BoomCacheNormalize.flatten, BoomCacheNormalize.pick,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, Bool.cond_not, Bool.not_or, Bool.not_and, Bool.not_not,
    Bool.xor_true, Bool.true_xor, bne, Bool.or_assoc, Bool.and_assoc, Bool.or_false,
    BitVec.getLsbD_ofBool, Bool.true_and, Bool.cond_true, BitVec.xor_assoc]
  all_goals congr 7
  all_goals grind only"""
    return _prove(code, strategy)


def _prove(code, strategy):
    if "bv_decide" not in code:
        return code
    old, goal = _definitions_and_goal(code)
    result, count = re.subn(r"^  all_goals bv_decide .*", strategy, code, flags=re.M)
    if count != 1 or _definitions_and_goal(result) != (old, goal):
        raise ValueError("unexpected cache packet proof")
    return "import BoomCacheNormalize\n" + result
