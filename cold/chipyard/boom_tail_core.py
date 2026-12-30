"""Check all remaining core.* updates in the BoomTile transitive support."""

from boom_deep import _prepare_banks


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
    return _prepare_banks(native, ref, mapping, names, digests, _group, "BoomReadBankCore")
