#!/usr/bin/env python3
"""Exercise the AXI4-to-TileLink scheduler proofs on real and mutated SV."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RTL = ROOT / "cold/chipyard"
sys.path.insert(0, str(RTL))

from bridge_proof import certificate


def check(out, failures=()):
    code = certificate(out)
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
    for pos in re.findall(r"Bridge.lean:(\d+):\d+: error: .*counterexample", log):
        prefix = "\n".join(code.splitlines()[: int(pos)])
        counterexamples.add(re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1])
    if result.returncode != int(bool(failures)) or counterexamples != set(failures):
        raise AssertionError(f"expected {failures}, got {counterexamples}\n{log}")


def test(out):
    path = out / "NativeAXI4TL.sv"
    original = (RTL / path.name).read_text()
    path.write_text(original)
    check(out)
    mutant = original
    for before, after in (
        ("prefer_write <= !writing", "prefer_write <= writing"),
        ("issue && (!writing || amo)", "issue && !writing"),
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
        if "unexpected bridge scheduler register writer" not in str(err):
            raise
    else:
        raise AssertionError("accepted a second preference register writer")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        test(Path(directory))
    print(
        "PASS AXI4 bridge arbitration and source safety at all supported queue depths"
    )
