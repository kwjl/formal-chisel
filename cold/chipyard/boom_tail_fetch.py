"""Remaining BOOM frontend registers and memories outside the predictor."""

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

    return _prepare_banks(native, ref, mapping, names, digests, group, "BoomReadBankFetch", factor)
