"""Remaining BOOM frontend registers and memories outside the predictor."""

import re

import boom_frontier
import boom_wide
from boom_deep import _prepare_banks


def _prepare(native, ref, mapping, names, digests):
    widths = dict(ref.signature["state"])

    def group(name):
        path, _, _ = name.rpartition(".")
        if widths[name] > 800:
            return name
        if path.startswith("frontend.icache.dataArray"):
            return "Addresses"
        if path.startswith("frontend.ftq."):
            return "QueueAddresses"
        if path in ("frontend.icache", "frontend.fb", "frontend.ftq"):
            return path
        return "Misc"

    def factor(key, fields, body, pins):
        if key == "frontend.icache":
            return boom_wide.read_miter(body, pins)
        if len(fields) == 1 and widths[fields[0]] >= 2000:
            memory, = fields
            module = boom_wide if memory.startswith("frontend.icache.") else boom_frontier
            return module._ram_miter(native, ref, memory, body, pins)
        return body

    banks = _prepare_banks(native, ref, mapping, names, digests, group, "BoomReadBankFetch", factor)
    if "commands" not in mapping:
        return banks
    return [(name, fields, pins, _kernel_updates(code, fields[0]))
            for name, fields, pins, code in banks]


_FTQ = {"frontend.ftq.ghist_0_ext.Memory", "frontend.ftq.ghist_1_ext.Memory",
        "frontend.ftq.meta_ext.Memory"}


def _kernel_updates(code, field):
    """Preserve the frontend miter and normalize its priority and history expressions."""
    if "bv_decide" not in code:
        return code
    old, goal = boom_frontier._definitions_and_goal(code)
    if field in _FTQ:
        strategy = """  all_goals simp only [BoomCoreNormalize.cmp8, BoomCoreNormalize.lowMux,
    BoomCoreNormalize.lowAppend, BitVec.extractLsb'_and,
    BoomCoreNormalize.priority, BoomCoreNormalize.nonzero, BoomCoreNormalize.spread,
    BoomCoreNormalize.squash]
  all_goals simp (disch := decide) only [BitVec.extractLsb'_extractLsb'_of_le,
    Bool.or_assoc, Bool.and_assoc, Bool.xor_true, Bool.not_or, Bool.not_not, bne]"""
    elif field.startswith("frontend.icache.dataArray"):
        strategy = """  all_goals simp only [BoomCoreNormalize.cmp8, BoomCoreNormalize.lowMux,
    BoomCoreNormalize.lowAppend, BitVec.extractLsb'_and,
    BoomCoreNormalize.align, BoomCoreNormalize.alignWord,
    BoomCoreNormalize.priority, BoomCoreNormalize.nonzero, BoomCoreNormalize.spread,
    BoomCoreNormalize.squash, BoomCoreNormalize.skipMux, BoomCoreNormalize.swapPred,
    BoomCoreNormalize.lowOne, BoomCoreNormalize.vectorMux, BoomCoreNormalize.keepTop]
  all_goals simp only [BoomCoreNormalize.absorb, BoomCoreNormalize.alignSix]
  all_goals simp only [BoomNormalize.oneEq, Bool.and_assoc, Bool.xor_true,
    Bool.cond_true, Bool.cond_not, BoomCoreNormalize.priorityMux, BoomCoreNormalize.gateMux]
  all_goals simp (disch := decide) only [
    BoomCoreNormalize.laneMux, BoomCoreNormalize.laneSlice, Bool.cond_not,
    Bool.or_assoc, Bool.and_assoc, Bool.xor_true, Bool.not_or, Bool.not_not, bne]
  all_goals simp (disch := decide) only [BoomCoreNormalize.gateMux, BoomCoreNormalize.priorityMux,
    BoomCoreNormalize.hiNibble, BoomCoreNormalize.loNibble,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le,
    Nat.reduceSub, BitVec.extractLsb'_eq_self]
  all_goals simp only [Nat.reduceAdd, Nat.reduceSub, BitVec.extractLsb'_eq_self]"""
    else:
        return code
    result, count = re.subn(r"^  all_goals bv_decide .*", strategy, code, flags=re.M)
    if count != 1 or boom_frontier._definitions_and_goal(result) != (old, goal):
        raise ValueError("unexpected frontend update proof")
    return "import BoomCoreNormalize\nimport BoomNormalize\n" + result
