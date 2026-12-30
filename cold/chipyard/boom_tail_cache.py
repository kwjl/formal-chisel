"""Compare the remaining cache, page walker and load/store transitions."""

import re

from boom_deep import _prepare_banks
from boom_frontier import _ram_miter


def _group(name):
    """Separate dynamic RAM writes from banked register updates."""
    path, _, field = name.rpartition(".")
    if path.startswith("dcache.data.") and field == "Memory":
        return "Data_" + name
    if path.startswith("dcache.mshrs"):
        if field == "mem":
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


def _prepare(native, ref, mapping, names, digests):
    def factor(group, fields, body, pins):
        if group.startswith("Data_"):
            memory, = fields
            return _ram_miter(native, ref, memory, body, pins, split_commands=_payload)
        if group.endswith(".sdq_ext.mem"):
            memory, = fields
            return _ram_miter(native, ref, memory, body, pins)
        return body

    return _prepare_banks(native, ref, mapping, names, digests, _group,
                          "BoomReadBankCache", factor=factor)
