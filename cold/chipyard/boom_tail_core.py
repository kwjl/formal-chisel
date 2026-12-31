"""Check all remaining core.* updates in the BoomTile transitive support."""

import re

from boom_deep import _prepare_banks
from boom_frontier import _definitions_and_goal


def _group(name):
    """Group issue slots by column and keep independent arithmetic cones apart."""
    if not name.startswith("core."):
        raise ValueError(f"unexpected non-core state {name}")
    path, _, field = name.rpartition(".")
    if field == "Memory":
        if path.startswith("core.fp_pipeline.fregfile."):
            return "Wide_" + name
        return path
    if ".slots_" in path:
        return path.rsplit(".slots_", 1)[0]
    if path.startswith("core.fp_pipeline.fp_exe_"):
        if ".fpu.fpu." in path:
            return path.split(".fpu.fpu.", 1)[1].split(".", 1)[0]
        if "io_fdiv" in path:
            return "FDiv"
        return "Fpu" if "fpu" in path else "FP"
    if path.endswith(".busytable"):
        return "Busy"
    if "rename_stage" in path:
        return path
    if path.startswith("core.alu_exe_unit"):
        return "ALU"
    if path.startswith("core.mem_exe_unit"):
        return "MemUnit"
    if path.startswith("core.unique_exe_unit"):
        return "Unique"
    if path == "core.rob":
        return "Rob"
    return "Core"


def _prepare(native, ref, mapping, names, digests):
    banks = _prepare_banks(native, ref, mapping, names, digests, _group, "BoomReadBankCore")
    if "commands" not in mapping:
        return banks
    return [(name, fields, pins, _kernel_updates(code, _group(fields[0])))
            for name, fields, pins, code in banks]


def _kernel_updates(code, group="fpiu"):
    """Normalize register enables and read/write commands without a SAT oracle."""
    if "bv_decide" not in code:
        return code
    old, goal = _definitions_and_goal(code)
    if group in ("core.imm_rename_stage.freelist", "core.imm_rename_stage"):
        control = ("BoomCoreNormalize.hold" if group.endswith(".freelist") else
                   "BoomCoreNormalize.invBitEnable, BoomCoreNormalize.invEnable, "
                   "BoomCoreNormalize.forcedHold")
        strategy = f"""  all_goals simp only [{control}, BoomCoreNormalize.nonzero,
    BoomCoreNormalize.priority, BoomCoreNormalize.zeroFirst, BitVec.getLsbD_ofBool,
    BitVec.getLsbD_and]
  all_goals simp (disch := decide) only [BoomCoreNormalize.eraseGuard, Nat.reduceSub,
    if_neg, BitVec.getLsbD_append, BitVec.getLsbD_ofBool, Bool.and_false, Bool.false_or,
    Bool.not_or, Bool.not_and, Bool.not_not, Nat.zero_lt_succ, if_true, decide_true,
    Bool.true_and, Bool.xor_true, Bool.cond_not, Bool.or_assoc, Bool.and_assoc, bne]"""
    elif group == "core.pregfile.regfile_ext":
        strategy = """  all_goals simp only [BoomCoreNormalize.align, BoomCoreNormalize.select8,
    BitVec.ule_eq_not_ult, Bool.xor_true, Bool.cond_not, Bool.or_assoc, Bool.and_assoc, bne]"""
    elif group == "Wide_core.fp_pipeline.fregfile.rfs_0.rf.regfile_ext.Memory":
        strategy = """  all_goals simp only [BoomCoreNormalize.top3, BoomCoreNormalize.low2,
    Bool.not_not, Bool.xor_true, bne]
  all_goals simp only [BoomCoreNormalize.orBit, BoomCoreNormalize.fpExp,
    BoomCoreNormalize.fpPrefix]"""
    elif group == "fpiu":
        strategy = "  all_goals simp only [BoomCoreNormalize.enable, BoomCoreNormalize.bitEnable]"
    elif group in ("core.bregfile.regfile_ext", "core.fp_pipeline.fp_exe_unit_0.queue.ram_ext"):
        strategy = "  all_goals simp only [BitVec.extractLsb'_append_eq_left, Bool.and_assoc, Bool.or_assoc]"
    else:
        return code
    result, count = re.subn(r"^  all_goals bv_decide .*", strategy, code, flags=re.M)
    if count != 1 or _definitions_and_goal(result) != (old, goal):
        raise ValueError(f"unexpected core update proof for {group}")
    return "import BoomCoreNormalize\n" + result
