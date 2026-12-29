#!/usr/bin/env python3
"""Exercise the AXI4-to-TileLink scheduler proofs on real and mutated SV."""

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RTL = ROOT / "cold/chipyard"
sys.path.insert(0, str(RTL))

from bridge_proof import certificate, equivalence


def check(out, failures=(), *, wiring_only=False):
    code = (
        "import Std\nset_option maxRecDepth 4096\nset_option maxHeartbeats 1500000\n"
        + equivalence(out)
        if wiring_only
        else certificate(out)
    )
    filename = out / "Bridge.lean"
    filename.write_text(code)
    local = ROOT / ".tools/lean/bin/lean"
    lean = os.getenv("LEAN") or (str(local) if local.is_file() else "lean")
    result = subprocess.run(
        [lean, "-DwarningAsError=true", filename],
        capture_output=True,
        text=True,
        timeout=90,
        check=False,
    )
    log = result.stdout + result.stderr
    counterexamples = set()
    errors = re.findall(
        r"Bridge.lean:(\d+):\d+: error: .*(?:counterexample|tactic 'rfl' failed)", log
    )
    for pos in errors:
        prefix = "\n".join(code.splitlines()[: int(pos)])
        counterexamples.add(re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1])
    if (
        result.returncode != int(bool(failures))
        or counterexamples != set(failures)
        or log.count("error:") != len(errors)
    ):
        raise AssertionError(f"expected {failures}, got {counterexamples}\n{log}")


def test(out):
    path = out / "NativeAXI4TL.sv"
    original = (RTL / path.name).read_text()
    path.write_text(original)
    check(out)
    mutant = original
    for before, after in (
        ("prefer_write <= !writing", "prefer_write <= writing"),
        ("selected_read || (issue && amo)", "selected_read"),
        ("if (!reserved[s])", "if (reserved[s])"),
        ("read_index + 1'b1", "read_index - 1'b1"),
        ("rd <= rd + 1'b1", "rd <= rd - 1'b1"),
    ):
        if original.count(before) != 1:
            raise AssertionError("stale bridge mutation: " + before)
        mutant = mutant.replace(before, after)
    path.write_text(mutant)
    check(
        out,
        [
            "bridge_4_4_0_equivalent",
            "arbitration",
            "reservation",
            "sources2",
            "sources4",
            "sources8",
            "sources16",
            "burst_step",
            "queue4",
            "queue8",
            "queue16",
        ],
    )
    path.write_text(
        original.replace(
            "endmodule", "always @(posedge clock) prefer_write <= 0;\nendmodule", 1
        )
    )
    try:
        certificate(out)
    except ValueError as err:
        if "cannot import SystemVerilog" not in str(err):
            raise
    else:
        raise AssertionError("accepted an undeclared preference register writer")

    # Two harts share a geometry and one uses a distinct AXI profile.
    # A parent-only fault and a FIFO-only fault must each fail both proofs.
    a = {"protocol": "axi4", "depth": 2, "idBits": 1}
    b = {"protocol": "axi4wt", "depth": 16, "idBits": 8}
    (out / "fabric.json").write_text(json.dumps({"adapters": {"x": a, "y": a, "z": b}}))
    path.write_text(original.replace("r_data[rd_slot]", "r_data[ rd_slot ]"))
    check(out, wiring_only=True)
    for before, after in [
        ("r_done[rd_slot] <= 1;", "r_done[result_slot] <= 1;"),
        ("assign head = data[rd];", "assign head = data[wr];"),
    ]:
        assert original.count(before) == 1
        path.write_text(original.replace(before, after))
        failures = {"bridge_2_1_0_equivalent", "bridge_16_8_1_equivalent"}
        if "assign head" in before:
            for depth, widths in [(2, (73, 79, 85)), (16, (73, 86, 92))]:
                failures.update(f"head_{depth}_{w}_correct" for w in widths)
        check(out, failures, wiring_only=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        test(Path(directory))
    print(
        "PASS AXI4 bridge arbitration and source safety at all supported queue depths"
    )
