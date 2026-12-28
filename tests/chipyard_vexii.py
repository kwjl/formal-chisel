#!/usr/bin/env python3
"""Opt-in Scala reference check for the Chipyard VexiiRiscv launcher."""

import re
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import vexii
from sources import circt_verilog


def check(tmp):
    launcher = tmp / "bin"
    vexii.launcher(launcher)
    directory = tmp / "VexiiRiscv"
    directory.mkdir()
    fixed = vexii.command()
    args = [*fixed, "--region", "base=80000000,size=80000000,main=1,exe=1",
            "--region", "base=0,size=80000000,main=0,exe=1"]
    rtl = directory / f"{vexii.TOP}.v"

    def run(command, error=None):
        # Scala's Process passes the entire quoted Test/runMain as one argument.
        proc = subprocess.run([launcher / "sbt", shlex.join(command)], cwd=directory,
                              text=True, capture_output=True)
        ok = proc.returncode == 0 if error is None else proc.returncode != 0 and error in proc.stderr
        if not ok:
            raise SystemExit(f"Unexpected launcher result for {command}: {proc.stdout}\n{proc.stderr}")

    run(["Test/runMain", "other.Main"], "Expected the Chipyard GenerateTilelink command")
    run([*fixed, "--region", "invalid"], "Expected the Chipyard GenerateTilelink command")
    run(args)
    ir = subprocess.check_output(
        [circt_verilog(), "--ir-hw", "--single-unit", f"--top={vexii.TOP}", rtl.name],
        cwd=directory, text=True,
    )
    modules = set(re.findall(r"^  hw.module (?:private )?@(\w+)", ir, re.M))
    if not {vexii.TOP, "VexiiRiscv", "RegFileMem", "FpuSqrt", "DivRadix"} <= modules:
        raise SystemExit("Incomplete VexiiRiscv TileLink hierarchy")
    identity = rtl.stat()
    run(args)
    current = rtl.stat()
    if identity.st_ino != current.st_ino or identity.st_mtime_ns != current.st_mtime_ns:
        raise SystemExit("Repeated generation for an identical hart")
    run([*args[:-1], "base=0,size=40000000,main=0,exe=1"], "Inconsistent VexiiRiscv definition")
    rtl.write_text("// mutated\n")
    run(args, "Inconsistent VexiiRiscv definition")
    print(f"PASS: VexiiRiscv launcher, hart reuse and {len(modules)} elaborated CPU modules")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
