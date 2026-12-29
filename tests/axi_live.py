#!/usr/bin/env python3
"""Check AXI liveness and reject schedulers that still satisfy safety."""

import json
import tempfile
from pathlib import Path

from axi_proof_rtl import ROOT, axi_proof, check, mutate, native


def live(out, depth, *, broken=False):
    (out / "fabric.json").write_text(json.dumps({"transactions": depth}))
    graph = native(axi_proof.certificate(out))
    template = (ROOT / "formal/AXILive.lean.in").read_text()
    code = template.replace("@depth@", str(depth)).replace(
        "@ptr@", str(depth.bit_length() - 1)
    )
    check(out, "Memory", graph, emit=True)
    if not broken:
        check(out, "AXILive", code)
        return

    # First reject both scheduler bugs independently against the correct
    # reference transition. Then check that a model with matching bugs
    # still proves safety and agrees with the mutated RTL, but loses the
    # two independent progress theorems.
    faults = [
        ("eligible = done & priority_mask", "eligible = done"),
        ("!reset && ar_head != read_tail", "io_aw_ready && ar_head != read_tail"),
    ]
    for edit in faults:
        mutate(out, "NativeMemory", [edit])
        check(out, "MemoryRTL", axi_proof.refinement(out), ["memory_step"])
    mutate(out, "NativeMemory", faults)
    for before, after in (
        ("s.done &&& s.priority_mask", "s.done"),
        ("!i.reset && s.ar_head != s.read_tail", "i.io_aw_ready && s.ar_head != s.read_tail"),
    ):
        if graph.count(before) != 1:
            raise AssertionError(f"stale scheduler mutation for {before}")
        graph = graph.replace(before, after)
    check(out, "Memory", graph, emit=True)
    check(out, "MemoryRTL", axi_proof.refinement(out))
    check(out, "AXILive", code, ["closer", "ar_service"])


def test(out):
    mutate(out, "NativeResponses", [])
    mutate(out, "NativeMemory", [])
    for depth in (4, 8, 16):
        live(out, depth)
    live(out, 8, broken=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        test(Path(directory))
    print(
        "PASS AXI liveness and rejection of fixed response priority and gated AR starvation"
    )
