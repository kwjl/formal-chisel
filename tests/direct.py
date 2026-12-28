#!/usr/bin/env python3
"""Direct MLIR integration checks. Requires the prepared cold-build tools."""

import json
import os
import struct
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


def check_sharing(root):
    """Small binary Chisel fixtures exercise the fast path and its guards."""

    def word(n):
        return struct.pack(">i", n)

    def blob(data):
        return word(len(data)) + data

    def module(name, typ, body):
        return b"\x01" + blob(name) + word(1) + blob(b"i") + b"\0" + typ + blob(body)

    def instance(name, target, async_reset=False):
        source = b"\x01" + blob(b"i")
        if async_reset:
            source = b"\x08" + blob(b"asAsyncReset") + word(1) + source + word(0)

        return b"\x04" + blob(name) + blob(target) + b"\x06\x02\x01" + blob(name) + blob(b"i") + source

    uint = b"\x01" + word(1)
    for label, typ, second, annotations, expected in (
        ("equal", uint, b"", [], 1),
        ("different", uint, b"\x0e", [], 0),
        ("inferred", b"\x01" + word(-1), b"", [], 0),
        ("async", b"\x05", b"", [], 0),
        # The leaves have the same abstract Reset port. Only the right-hand
        # instance receives an asynchronous reset from a primitive in Root.
        ("mixed", b"\x04", b"", [], 0),
        ("annotated", uint, b"", [{"class": "firrtl.passes.InlineAnnotation", "target": "~Root|Leaf"}], 0),
    ):
        directory = root / label
        directory.mkdir()
        events = directory / "fixture.fcb"
        events.write_bytes(
            b"FCB1"
            + blob(b"Root")
            + blob(json.dumps(annotations).encode())
            + word(3)
            + module(b"Leaf", typ, b"")
            + module(b"Duplicate", typ, second)
            + module(
                b"Root",
                typ if typ == b"\x05" else uint,
                instance(b"left", b"Leaf") + instance(b"right", b"Duplicate", label == "mixed"),
            )
        )
        result = subprocess.run(
            [BUILDER, events, "fast"], cwd=directory, capture_output=True, timeout=10, check=False
        )
        if result.returncode or json.loads(result.stdout)["shared_modules"] != expected:
            raise SystemExit(f"Unexpected sharing for {label}: {result.stdout!r} {result.stderr!r}")

    # A parent may differ in the symbol of an already interned child. A
    # similarly spelled string in another expression must remain literal.
    for label, change_leaf, change_parent, annotated, expected in (
        ("parent", False, False, False, 2),
        ("different_child", True, False, False, 0),
        ("different_parent", False, True, False, 1),
        ("annotated_parent", False, False, True, 1),
    ):
        directory = root / label
        directory.mkdir()
        events = directory / "hierarchy.fcb"
        annotations = (
            [{"class": "firrtl.passes.InlineAnnotation", "target": "~Root|Parent"}] if annotated else []
        )
        # Exercise nested statement counts before the instance.
        conditional = b"\x08\x01" + blob(b"i") + word(1) + b"\x0e" + word(0)
        events.write_bytes(
            b"FCB1"
            + blob(b"Root")
            + blob(json.dumps(annotations).encode())
            + word(5)
            + module(b"Leaf", uint, b"")
            + module(b"Leaf_10", uint, b"\x0e" if change_leaf else b"")
            + module(b"Parent", uint, conditional + instance(b"x", b"Leaf"))
            + module(
                b"Other", uint, conditional + instance(b"x", b"Leaf_10") + (b"\x0e" if change_parent else b"")
            )
            + module(b"Root", uint, instance(b"left", b"Parent") + instance(b"right", b"Other"))
        )
        result = subprocess.run(
            [BUILDER, events, "fast"], cwd=directory, capture_output=True, timeout=10, check=True
        )
        if json.loads(result.stdout)["shared_modules"] != expected:
            raise SystemExit(f"Unexpected sharing for {label}: {result.stdout!r}")


def main():
    with tempfile.TemporaryDirectory(prefix="fc-verify-") as tmp:
        root = Path(tmp)
        check_sharing(root)
        invalid = root / "invalid"
        for bad in [b"FIRRTL version 3.3.0\n", b"FCB1\0\0\0\x08Boom"]:
            invalid.write_bytes(bad)
            test = subprocess.run([BUILDER, invalid, "fast"], cwd=root, check=False, capture_output=True)
            if test.returncode != 1 or b"direct MLIR:" not in test.stderr or (root / "filelist.f").exists():
                raise SystemExit("Builder failed to reject malformed events cleanly")

        # Wire elimination or propagation before cycle detection can silently
        # erase a live feedback dependency. Exercise both CIRCT profiles.
        cycle = root / "Cycle.scala"
        cycle.write_text("""class Cycle extends Module {
  val io = IO(new Bundle {
    val a = Input(Bool())
    val y = Output(Bool())
  })
  val loop = Wire(Bool())
  loop := io.a ^ loop
  io.y := loop
}
""")
        events = root / "cycle.fcb"
        subprocess.run([BUILDER.parent / "chisel", "--module", events, "Cycle", cycle], cwd=root, check=True)
        for profile in ("fast", "release"):
            result = subprocess.run(
                [BUILDER, events, profile], cwd=root, capture_output=True, timeout=10, check=False
            )
            if result.returncode != 1 or b"combinational cycle" not in result.stderr:
                raise SystemExit(f"{profile} failed to diagnose a live combinational cycle")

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
                or bool(metrics["direct"]["shared_modules"]) != (profile == "fast")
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
