#!/usr/bin/env python3
"""Check the tagged sector cache and AXI engine before and after CIRCT lowering."""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "cold/chipyard"
TOOLS = ROOT / ".tools/cold"
MEMORY = SOURCES / "NativeMemory.sv"
MERGER = SOURCES / "NativeResponses.sv"
BENCH = Path(__file__).resolve().with_suffix(".sv")
sys.path.insert(0, str(SOURCES))

from sources import circt_verilog


def test(out):
    def run(*args):
        subprocess.run(args, cwd=out, check=True, timeout=30)

    circt = circt_verilog()
    firtool = os.environ.get("FIRTOOL") or shutil.which("firtool", path=str(Path(circt).parent))
    verilator = os.environ.get("VERILATOR") or shutil.which("verilator")

    def round_trip(top, source, flags, simulate):
        run(
            circt, "--single-unit", "--ir-hw", "-DSYNTHESIS", f"--top={top}", *flags, source, "-o", "dut.mlir"
        )
        if firtool:
            run(
                firtool,
                "--format=mlir",
                "--verilog",
                "--lowering-options=disallowLocalVariables,noAlwaysComb",
                "dut.mlir",
                "-o",
                "lowered.sv",
            )
            run(*simulate, "-DSYNTHESIS", "-DFC_MEMORY_LOWERED", "lowered.sv", BENCH)
            run("vvp", "sim")
        if verilator:
            run(verilator, "--lint-only", "--top-module", top, *flags, source)

    for depth in (2, 4, 8, 16):
        simulate = ("iverilog", "-g2012", "-s", "test", f"-Ptest.DEPTH={depth}", "-o", "sim")
        run(*simulate, MEMORY, BENCH)
        run("vvp", "sim")
        round_trip("NativeMemory", MEMORY, [f"-GDEPTH={depth}"], simulate)

    # Small direct-mapped memory with a 256-byte index period.
    boot = out / "boot.bin"
    boot.write_bytes(bytes(range(64)))
    run(
        TOOLS / "chisel",
        "--compile-module",
        "platform.ir",
        "NativePlatform",
        SOURCES / "NativePlatform.scala",
    )
    run(
        TOOLS / "chisel",
        "--run-module",
        "platform.fcb",
        "platform.ir",
        f"--sequence=bootWords={boot}",
        "cacheLines=16",
        "ramLo=28",
        "ramPrefix=8",
        "romLo=16",
        "romPrefix=1",
        "clintLo=16",
        "clintPrefix=512",
        "plicLo=26",
        "plicPrefix=3",
    )
    run(TOOLS / "direct", "platform.fcb", "fast")
    simulate = ("iverilog", "-g2012", "-s", "test_cache", "-o", "sim", "-f", "filelist.f")
    run(*simulate, "-DSYNTHESIS", MERGER, BENCH)
    run("vvp", "sim")
    round_trip("NativeResponses", MERGER, [], simulate)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(tmp))
