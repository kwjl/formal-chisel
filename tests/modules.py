#!/usr/bin/env python3
"""Native source-only compilation through CIRCT, without the linked port."""

import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / ".tools/upstream"
BOOM = SOURCES / "boom/src/main/scala/v4"
ROCKET = SOURCES / "rocket-chip/src/main/scala/rocket"
FC = ROOT / "target/release/fc"


def run(work, name, files, **params):
    cmd = [FC, "module", "--class", name, "--out", work]
    for key, value in params.items():
        cmd.extend(["--param", f"{key}={value}"])
    # No external tool on PATH can supply a reference compiler.
    env = dict(os.environ, JAVA_HOME=str(work), PATH=str(work), JDK_JAVA_OPTIONS="--invalid")
    subprocess.run([*cmd, *files], env=env, cwd=work, check=True)
    return (work / (name + ".sv")).read_text()


def width(sv, signal, bits):
    if not re.search(rf"\[{bits - 1}:0\]\s+{signal}\b", sv):
        raise SystemExit(f"Expected {bits} bits for {signal}")


def main():
    with tempfile.TemporaryDirectory(prefix="fc-module-") as tmp:
        work = Path(tmp)
        for n in [8, 24]:
            age = run(work, "ForwardingAgeLogic", [BOOM / "lsu/lsu.scala"], n=n)
            width(age, "io_matches", n)
        ras = run(work, "BoomRAS", [BOOM / "ifu/bpd/ras.scala"], nRasEntries=32, vaddrBitsExtended=40)
        width(ras, "io_read_addr", 40)
        for bits in (32, 64):
            alu = run(
                work,
                "RocketALU",
                [ROCKET / "ALU.scala", ROCKET / "Consts.scala"],
                xLen=bits,
                useZbb=1,
                useZbs=1,
                usingConditionalZero=0,
            )
            width(alu, "io_in1", bits)
            width(alu, "io_out", bits)
        for bits in [32, 64, 128]:
            alu = run(work, "AMOALU", [ROCKET / "AMOALU.scala", ROCKET / "Consts.scala"], operandBits=bits)
            width(alu, "io_lhs", bits)
            width(alu, "io_out", bits)
        rejected = subprocess.run(
            [FC, "module", "--class", "BoomCore", "--out", work, BOOM / "exu/core.scala"],
            capture_output=True,
            check=False,
        )
        if rejected.returncode == 0 or (work / "BoomCore.sv").exists():
            raise SystemExit("Unsupported class silently substituted")
    print("PASS: standalone unmodified Chisel generators, parameterized SV widths, no fallback")


if __name__ == "__main__":
    main()
