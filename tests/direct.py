#!/usr/bin/env python3
"""Direct MLIR integration checks. Requires the prepared cold-build tools."""

import json
import os
import subprocess
import tempfile
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FC = ROOT / "target/release/fc"
BUILDER = ROOT / ".tools/cold/direct"


def build(directory, *options, env=None):
    subprocess.run([FC, "cold", "--out", directory, *options], cwd=ROOT, env=env, check=True)
    return json.loads((directory / "metrics.json").read_text())


def main():
    with tempfile.TemporaryDirectory(prefix="fc-verify-") as tmp:
        root = Path(tmp)
        invalid = root / "invalid"
        for bad in [b"FIRRTL version 3.3.0\n", b"FCB1\0\0\0\x08Boom"]:
            invalid.write_bytes(bad)
            test = subprocess.run([BUILDER, invalid, "fast"], cwd=root, check=False, capture_output=True)
            if test.returncode != 1 or b"direct MLIR:" not in test.stderr or (root / "filelist.f").exists():
                raise SystemExit("Builder failed to reject malformed events cleanly")

        # The JVM branch uses an absolute java path. An invalid launcher option
        # catches that fallback even if a working JDK is installed.
        missing = str(root / "absent")
        env = dict(
            os.environ,
            JAVA_HOME=missing,
            FIRTOOL=missing,
            CLASSPATH=missing,
            JDK_JAVA_OPTIONS="--fc-test-forbid-jvm",
        )
        jvm = root / "jvm"
        build(jvm, "--frontend", "jvm", "--ir", "firrtl", "--profile", "release")
        oracle = build(root / "oracle", "--frontend", "jvm", "--ir", "direct", "--profile", "fast")
        for frontend, profile in product(("native", "hybrid"), ("fast", "release")):
            out = root / f"{frontend}-{profile}"
            metrics = build(out, "--frontend", frontend, "--profile", profile, env=env)
            if (
                metrics["frontend"] != frontend
                or metrics["ir"] != "direct"
                or metrics["direct"]["mlir_ms"] <= 0
            ):
                raise SystemExit(f"{out.name} did not construct MLIR")
            if any(oracle[key] != metrics[key] for key in ("input_bytes", "input_digest")):
                raise SystemExit(f"{out.name} differs from Scala Chisel before lowering")
            for name in ("BoomCluster.sv", "HartId.lean"):
                if (out / name).read_bytes() != (jvm / name).read_bytes():
                    raise SystemExit(f"{out.name} changed {name}")
            if frontend == "hybrid":
                if metrics.get("diplomacy_lean_ms", 0) <= 0:
                    raise SystemExit(f"{out.name} skipped the crossbar proof")
                for name in ("Diplomacy.lean", "negotiation.json"):
                    content = (out / name).read_bytes()
                    if not content:
                        raise SystemExit(f"{out.name} produced an empty {name}")
                    if profile == "release" and content != (root / "hybrid-fast" / name).read_bytes():
                        raise SystemExit(f"{out.name} changed {name}")

        rejected = root / "rejected"
        checker = root / "reject-proof"
        checker.write_text('#!/bin/sh\ntest -s "$2" && echo "rejecting $2" >&2\nexit 1\n')
        checker.chmod(0o700)
        test = subprocess.run(
            [FC, "cold", "--out", rejected],
            cwd=ROOT,
            env=dict(env, LEAN=str(checker)),
            check=False,
            capture_output=True,
        )
        if not test.returncode or b"rejecting " not in test.stderr or rejected.exists():
            raise SystemExit("Lean failure must prevent publication")
    print("PASS: direct MLIR, matched release and fast RTL, mandatory Lean and input checks")


if __name__ == "__main__":
    main()
