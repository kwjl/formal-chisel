#!/usr/bin/env python3
"""Compile modified native design sources and reject invalid generator programs."""

import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHISEL = ROOT / ".tools/cold/chisel"
FC = ROOT / "target/release/fc"


def main():
    with tempfile.TemporaryDirectory(prefix="fc-source-") as tmp:
        work = Path(tmp)
        source = work / "design"
        shutil.copytree(ROOT / "cold/boom", source)
        absent = str(work / "missing")
        env = dict(
            os.environ,
            FIRTOOL=absent,
            JAVA_HOME=absent,
            CLASSPATH=absent,
            JDK_JAVA_OPTIONS="--fc-test-forbid-jvm",
        )

        def build(out):
            subprocess.run([FC, "cold", "--source", "design", "--out", out], cwd=work, check=True, env=env)
            metrics = json.loads((work / out / "metrics.json").read_text())
            if metrics["heap_args"] or metrics["lean_ms"] <= 0:
                raise SystemExit("Expected JVM-free elaboration and mandatory Lean")
            return metrics["input_digest"], hashlib.sha256(
                (work / out / "BoomCluster.sv").read_bytes()
            ).digest()

        original = build("original")
        # This reset value controls all instances of the scheduler slot.
        slot = source / "IssueSlot.nch"
        before = slot.read_text()
        reset = "val slot_valid = RegInit(U1, clock, reset, 0.U(1.W))"
        if before.count(reset) != 1:
            raise SystemExit("Expected the scheduler valid-bit initializer")
        slot.write_text(before.replace(reset, reset.replace("0.U", "1.U")))
        changed = build("changed")
        if any(a == b for a, b in zip(original, changed)):
            raise SystemExit("A generator edit must change both events and RTL")
        slot.write_text(before)

        for filename, old, replacement in [
            ("DecodeUnit.nch", 'invInputs, "???', 'invInputs, "??X'),
            ("BoomTile.nch", "Module(BoomCore)", "Module(MissingCore)"),
            ("BoomTile.nch", "Module(BoomCore)", "Module(BoomTile)"),
            ("BoomTile.nch", "core.reset := reset", "core.reset := reset trailing"),
            ("BoomRAS.scala", "when (io.write_valid)", "unsupported (io.write_valid)"),
            ("IssueUnitCollapsing.nch", "for i in 0 until ", "for i in 999999 until "),
            ("LargeBoom.nch", "nRasEntries=32", "nRasEntries=invalid"),
        ]:
            file = source / filename
            valid = file.read_text()
            if old not in valid:
                raise SystemExit(f"Invalid test mutation in {filename}")
            file.write_text(valid.replace(old, replacement, 1))
            target = work / "invalid.fcb"
            result = subprocess.run(
                [CHISEL, source, target], cwd=work, env=env, check=False, capture_output=True
            )
            if result.returncode != 1 or target.exists() or b"native Chisel:" not in result.stderr:
                raise SystemExit(f"Invalid source in {filename} was not rejected cleanly")
            file.write_text(valid)
    print("PASS: editable native source, changed RTL, invalid generator diagnostics")


if __name__ == "__main__":
    main()
