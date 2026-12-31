"""Fourth layer of BOOM next-state comparisons over the complete tile imports."""

from collections import defaultdict
import json

from boom_equiv import miter
import boom_frontier


_REGISTER_FILES = (
    "core.iregfile.rfs_0.rf.regfile_ext.Memory",
    "core.iregfile.rfs_1.rf.regfile_ext.Memory",
)
_WIDE = (
    "frontend.icache.tag_array_ext.Memory",
    "ptw.l2_tlb_ram_ext.mem",
    "ptw.l2_tlb_ram_ext.Memory",
)


def _group(name):
    """Bound bit-vector solver memory while sharing repeated decode cones."""
    path, _, field = name.rpartition(".")
    if name in _WIDE or name in _REGISTER_FILES:
        return "Wide_" + name
    if name == "dcache.meta_0.tag_array_ext.Memory":
        return "DTag"
    if name == "core.immregfile.regfile_ext.Memory":
        return "Imm"
    if name.startswith("dcache.mshrs."):
        return "MSHR"
    if path.startswith(("dcache", "buffer")):
        return "DCache"
    if path == "lsu":
        if field.startswith("stq_uop_"):
            return "StUop" + str(int(field.split("_", 3)[2]) // 4)
        if field.startswith(("stq_", "ldq_")):
            return "Queues"
        return "Lsu"
    if path.startswith("lsu."):
        return "Dtlb"
    if path.startswith("frontend.bpd"):
        return "Predict"
    if path in ("frontend.f3", "frontend.f4", "frontend.f3_bpd_queue"):
        return "Fetch"
    if path == "frontend.tlb":
        return "Itlb"
    if path.startswith(("frontend", "ptw")):
        return "Front"
    if path == "core.rob":
        return "Rob"
    if ".slots_" in path:
        return path.rsplit(".slots_", 1)[0]
    if "freelist" in path:
        return "Free"
    if path.startswith("core.iregfile"):
        return "IRF"
    if "rename" in path:
        return "Rename"
    if path.startswith("core.") and "exe_unit" in path:
        return "Ex"
    return "Core"


def _prepare(native, ref, mapping, names, digests):
    return _prepare_banks(native, ref, mapping, names, digests, _group, "BoomReadBankDeep")


def _prepare_banks(native, ref, mapping, names, digests, group_by, prefix, factor=None):
    """Emit one equality over complete imported transitions per solver batch.

    A custom factor(group, fields, body, pins) can introduce intermediate
    lemmas. Keep both imported definitions and the original equality goal.
    """
    groups = defaultdict(list)
    widths = dict(ref.signature["state"])
    for field in sorted(names):
        if field not in widths or field not in native.results:
            raise ValueError(f"unmatched BOOM state {field}")
        groups[group_by(field)].append(field)
    modules = []
    for i, (group, fields) in enumerate(groups.items()):
        body, pins = miter(native, ref, mapping, fields, state=True, large=True)
        definitions, goal = boom_frontier._definitions_and_goal(body)
        if any(n in mapping.get("commands", {}) for n in fields):
            # The array slot now carries the command. No array write to factor.
            pass
        elif factor is not None:
            body = factor(group, fields.copy(), body, pins.copy())
        elif group == "Ex":
            # The shared execution arbiters can exceed a minute of wall
            # time in the SAT solver when the other banks are busy.
            body = body.replace("(timeout := 60)", "(timeout := 240)")
        elif group.startswith("Wide_") or group == "DTag":
            memory, = fields
            if memory in _WIDE:
                from boom_wide import _ram_miter
                body = _ram_miter(native, ref, memory, body, pins)
            else:
                body = boom_frontier._ram_miter(native, ref, memory, body, pins)
        # Even with different SSA names, unfolding can close an identical
        # immediate RAM update by reflexivity. Solve all residual goals.
        body = body.replace("  bv_decide ", "  all_goals bv_decide ")
        _, factored_goal = boom_frontier._definitions_and_goal(body)
        if not body.startswith(definitions) or factored_goal != goal:
            raise ValueError(f"factoring changed BOOM transition or goal in {group}")
        name = f"{prefix}{i}"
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
