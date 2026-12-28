#!/usr/bin/env python3
"""Rebuild the tools and cluster offline without the reference or migration."""

import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    with tempfile.TemporaryDirectory(prefix="fc-isolated-") as temp:
        work = Path(temp)
        for name in (
            "Makefile",
            "examples/RocketBoundary.scala",
            "Cargo.toml",
            "Cargo.lock",
            "cold/sdk.sh",
            "cold/src/main/scala/Elaborate.scala",
        ):
            (work / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, work / name)
        for name in ("src", "formal", "cold/native", "cold/direct", "cold/boom", "cold/meta"):
            shutil.copytree(ROOT / name, work / name)
        # Only the pinned binary dependencies are provisioned. In particular
        # there is no Scala reference, prepared generator, build/ or cache.
        (work / ".tools").mkdir()
        for package in ("direct", "lean"):
            path = ROOT / ".tools" / package
            if path.is_dir():
                (work / ".tools" / package).symlink_to(path)
        # This tree contains only source archives extracted without Maven.
        for name in ("rocket-chip", "boom", "hardfloat"):
            src = Path(".tools/upstream") / name / ("hardfloat/src" if name == "hardfloat" else "src")
            shutil.copytree(ROOT / src, work / src)
        deny = work / "denied"
        deny.mkdir()
        for name in ("java", "javac", "scalac", "scala", "native-image", "sbt", "firtool"):
            exe = deny / name
            exe.write_text('#!/bin/sh\necho "$0" >> "$FORBIDDEN"\nexit 99\n')
            exe.chmod(0o755)
        log = work / "forbidden.log"
        env = dict(
            os.environ,
            JAVA_HOME=str(work / "absent"),
            CLASSPATH="",
            FORBIDDEN=str(log),
            JDK_JAVA_OPTIONS="--fc-test-forbid-jvm",
            PATH=str(deny) + os.pathsep + os.environ["PATH"],
            FIRTOOL=str(deny / "firtool"),
            CARGO_TARGET_DIR=str(work / "target"),
            CARGO_NET_OFFLINE="true",
        )
        subprocess.run(["make", "-j3", "cold"], cwd=work, env=env, check=True)
        # Force the upstream build to stand on its own. Keep only the
        # shared interface types and annotations, no port or manifest.
        for source in (work / "cold/boom").iterdir():
            if source.suffix in {".nch", ".scala"} and source.name != "Bundles.nch":
                source.unlink()
        subprocess.run(
            [work / "target/release/fc", "cold", "--frontend", "hybrid"],
            cwd=work,
            env=env,
            check=True,
        )
        for name in ("BoomCluster.sv", "HartId.lean"):
            if (work / "build/hybrid64" / name).read_bytes() != (work / "build/cold64" / name).read_bytes():
                raise SystemExit(f"Hybrid input changed {name}")
        if not (work / "build/hybrid64/Diplomacy.lean").is_file():
            raise SystemExit("Missing negotiated ID proof")
        reuse = subprocess.run(
            [work / "target/release/fc", "cold", "--out", "build/hybrid64"],
            cwd=work,
            env=env,
            capture_output=True,
            check=False,
        )
        if not reuse.returncode or b"hybrid verification files" not in reuse.stderr:
            raise SystemExit("Allowed a stale proof alongside unrelated RTL")
        # Check that Rocket can stand alone without even BOOM source files
        # or the BOOM annotation set. Both designs use the shared type schema.
        shutil.rmtree(work / ".tools/upstream/boom")
        (work / "cold/boom/annotations.json").unlink()
        rocket = work / "build/rocket64"
        subprocess.run(
            [
                work / "target/release/fc",
                "cold",
                "--frontend",
                "hybrid",
                "--design",
                "examples/RocketBoundary.scala",
                "--out",
                rocket,
            ],
            cwd=work,
            env=env,
            check=True,
        )
        info = json.loads((rocket / "metrics.json").read_text())
        if info["tile"] != "RocketTile" or not info["diplomacy_lean_ms"] or info["heap_args"]:
            raise SystemExit("Missing native RocketTile or Lean verification")
        subprocess.run(
            [
                "python3",
                ROOT / "tests/boom.py",
                "--tile",
                "rocket",
                "--cores",
                "64",
                "--sv",
                rocket / "RocketCluster.sv",
            ],
            cwd=ROOT,
            check=True,
        )
        if log.exists():
            raise SystemExit("Unexpected tool invocation " + log.read_text())
        out = work / "build/cold64"
        data = json.loads((out / "metrics.json").read_text())
        if (
            data["frontend"] != "native"
            or data["ir"] != "direct"
            or data["heap_args"]
            or data["lean_ms"] <= 0
            or not (out / "HartId.lean").is_file()
        ):
            raise SystemExit("Missing native build or proof")
        subprocess.run(
            ["python3", ROOT / "tests/boom.py", "--cores", "64", "--sv", out / "BoomCluster.sv"],
            cwd=ROOT,
            check=True,
        )
    print("PASS: rebuilt fc and both C++ tools and compiled both 64-hart designs without a JVM")


if __name__ == "__main__":
    main()
