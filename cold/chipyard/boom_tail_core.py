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
    return [(name, fields, pins, _kernel_updates(code)
             if _group(fields[0]) == "fpiu" else code)
            for name, fields, pins, code in banks]


def _kernel_updates(code):
    """Prove the unchanged FPIU equations using reset priority alone."""
    if "bv_decide" not in code:
        return code
    old, goal = _definitions_and_goal(code)
    strategy = "  all_goals simp only [BoomCoreNormalize.enable, BoomCoreNormalize.bitEnable]"
    result, count = re.subn(r"^  all_goals bv_decide .*", strategy, code, flags=re.M)
    if count != 1 or _definitions_and_goal(result) != (old, goal):
        raise ValueError("unexpected FPIU update proof")
    return "import BoomCoreNormalize\n" + result
