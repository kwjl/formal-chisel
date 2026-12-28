"""Simulate queued AXI4/TL transfers and check synthesis at each source depth."""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "cold/chipyard"
BRIDGE = SOURCES / "NativeAXI4TL.sv"
BENCH = Path(__file__).resolve().with_suffix(".sv")
sys.path.insert(0, str(SOURCES))

from sources import circt_verilog


def test(out):
    def run(*command):
        subprocess.run(command, cwd=out, timeout=30, check=True)

    circt = circt_verilog()
    firtool = os.environ.get("FIRTOOL") or shutil.which("firtool", path=str(Path(circt).parent))
    verilator = os.environ.get("VERILATOR") or shutil.which("verilator")
    for depth, bits in ((2, 1), (4, 4), (8, 5), (16, 8)):
        params = (f"DEPTH={depth}", f"ID_BITS={bits}")
        simulate = ("iverilog", "-g2012", "-s", "test", *(f"-Ptest.{p}" for p in params), "-o", "sim")
        run(*simulate, BRIDGE, BENCH)
        run("vvp", "sim")
        run(
            circt,
            "--single-unit",
            "--ir-hw",
            "-DSYNTHESIS",
            "--top=NativeAXI4TL",
            "-G",
            params[0],
            "-G",
            params[1],
            BRIDGE,
            "-o",
            "bridge.mlir",
        )
        if firtool:
            run(
                firtool,
                "--format=mlir",
                "--verilog",
                "--lowering-options=disallowLocalVariables,noAlwaysComb",
                "bridge.mlir",
                "-o",
                "lowered.sv",
            )
            run(*simulate, "-DSYNTHESIS", "-DFC_AXI4_LOWERED", "lowered.sv", BENCH)
            run("vvp", "sim")
        if verilator:
            run(verilator, "--lint-only", "--top-module", "NativeAXI4TL", *(f"-G{p}" for p in params), BRIDGE)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(tmp))
