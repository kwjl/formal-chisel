#!/usr/bin/env python3
"""Elaborate the unchanged RocketBoundary with the pinned JVM reference."""

import argparse
import hashlib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold"))
import prepare


def elaborate(output):
    java = (prepare.GEN / "java").read_text().strip()
    cp = (prepare.GEN / "classpath").read_text().strip()
    jars = [prepare.MAVEN / row.split()[1] for row in (prepare.HERE / "maven.lock").read_text().splitlines()]
    plugin = next(j for j in jars if j.name.startswith("chisel-plugin_"))
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="fc-rocket-") as tmp:
        subprocess.run(
            [
                java,
                "-cp",
                prepare.classpath(jars),
                "scala.tools.nsc.Main",
                "-classpath",
                cp,
                f"-Xplugin:{plugin}",
                "-d",
                tmp,
                ROOT / "examples/RocketBoundary.scala",
                ROOT / "tests/RocketOracle.scala",
            ],
            cwd=tmp,
            check=True,
        )
        subprocess.run(
            [java, "-cp", tmp + os.pathsep + cp, "cold.RocketOracle", output.resolve()],
            cwd=tmp,
            check=True,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / "build/fullrocket/reference.fcb")
    parser.add_argument("--compare", type=Path, help="compare the supplied native events byte for byte")
    args = parser.parse_args()
    if args.compare and args.compare.resolve() == args.out.resolve():
        parser.error("reference and native events must be separate files")
    elaborate(args.out)
    data = args.out.read_bytes()
    print(f"Scala RocketTile {len(data)} bytes SHA-256 {hashlib.sha256(data).hexdigest()}")
    if args.compare:
        if data != args.compare.read_bytes():
            raise SystemExit("Native RocketTile events differ from Scala Chisel")
        print("PASS: native RocketTile events match Scala Chisel")


if __name__ == "__main__":
    main()
