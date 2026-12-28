#!/usr/bin/env python3
"""Cold comparison of the same native fabric linked to native and Scala Large BOOM tiles."""

import argparse
import hashlib
import json
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from build import lean, publish
from native_system import ROOT, build, verify

sys.path.insert(0, str(ROOT / "cold"))
import prepare

DRIVER = ROOT / "target/release/fc"
SPEC = ROOT / "examples/products/boom64.yaml"


def generator_worker(out, mode, archive):
    """Time the actual public CLI, including its spec parser and process launches."""
    phases = {}
    if mode == "native":
        start = time.perf_counter()
        sources = out / "sources"
        prepare.sources(sources, native=True)
        ready = time.perf_counter()
        archive = out / "cold.fcgen"
        subprocess.run([DRIVER, "compile-generator", "--sources", sources, "--top", "ChipyardSystem",
                        "--output", archive], cwd=ROOT, check=True)
        phases.update(prepare=ready - start, compile_generator=time.perf_counter() - ready)
    start = time.perf_counter()
    subprocess.run([DRIVER, "elaborate", archive, "--spec", SPEC, "--out", out / "result"],
                   cwd=ROOT, check=True)
    phases["elaborate_lower_verify_publish"] = time.perf_counter() - start
    (out / "phases.json").write_text(json.dumps(phases))


def worker(out, scala):
    start = time.perf_counter()
    if scala:
        subprocess.run([sys.executable, ROOT / "cold/prepare.py", "--force"], cwd=ROOT, check=True)
        sources = prepare.SOURCE_DIR
    else:
        sources = out / "sources"
        prepare.sources(sources, native=True)
    ready = time.perf_counter()
    rtl = out / "new"
    rtl.mkdir()
    build(rtl, "boom", 64, {}, upstream=sources, scala_tile=scala)
    emitted = time.perf_counter()
    verify(rtl, "boom", 64, lean)
    verified = time.perf_counter()
    publish(rtl, out / "result", "boom", 64, "NativeSystem", "native-systems")

    (out / "phases.json").write_text(json.dumps({
        "prepare": ready - start, "generate_and_lower": emitted - ready,
        "rtl_import_and_lean": verified - emitted, "publish": time.perf_counter() - verified,
    }))


def sample(out, mode, archive=None):
    env = os.environ.copy()
    if mode != "scala":
        deny = out / "deny"
        deny.mkdir()
        for name in ("java", "javac", "scalac", "scala", "native-image", "sbt", "firtool"):
            exe = deny / name
            exe.write_text('#!/bin/sh\necho "$0" >> "$FORBIDDEN"\nexit 99\n')
            exe.chmod(0o755)
        env.update(JAVA_HOME=str(out / "absent"), CLASSPATH="", JDK_JAVA_OPTIONS="--fc-forbid-jvm",
                   PATH=str(deny) + os.pathsep + env["PATH"], FORBIDDEN=str(out / "forbidden"))
    command = [sys.executable, Path(__file__).resolve(), "--worker", mode, "--out", out]
    if archive:
        command.extend(["--archive", archive])
    start = time.perf_counter()
    subprocess.run(command, env=env, cwd=ROOT, check=True)
    elapsed = time.perf_counter() - start
    if (out / "forbidden").exists():
        raise RuntimeError("JVM or firtool launch on native path")
    if archive and mode == "native":
        if archive.exists():
            if archive.read_bytes() != (out / "cold.fcgen").read_bytes():
                raise RuntimeError("Cold generator archives differ")
        else:
            shutil.copyfile(out / "cold.fcgen", archive)
    result = out / "result"
    info = json.loads((result / "manifest.json").read_text())
    # Include every RTL byte, file order, configuration graph, proof, ROM and DTB.
    # Frontend-specific generator reports deliberately have different formats.
    fingerprint = hashlib.sha256()
    for name in [*info["rtl"], "filelist.f", "bootrom.bin", "fabric.json", "system.dtb",
                 "system.dts", "Platform.lean"]:
        value = hashlib.sha256((result / name).read_bytes())
        if value.hexdigest() != info["sha256"][name]:
            raise RuntimeError("Manifest does not match " + name)
        fingerprint.update(name.encode() + b"\0" + value.digest())
    print(f"{mode} {elapsed:.3f} s", flush=True)
    return elapsed, fingerprint.hexdigest(), json.loads((out / "phases.json").read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--generator", action="store_true", help="compare cold .fcgen builds and reuse")
    parser.add_argument("--worker", choices=["native", "scala", "reuse"], help=argparse.SUPPRESS)
    parser.add_argument("--archive", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--out", type=Path, default=ROOT / "build/chipyard/bench-system.json")
    args = parser.parse_args()
    if args.worker:
        if args.archive and args.worker != "scala":
            generator_worker(args.out, args.worker, args.archive)
        else:
            worker(args.out, args.worker == "scala")
        return
    if args.runs < 1:
        parser.error("expected a positive number of runs")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out.parent.absolute()) as tmp:
        compare(args, Path(tmp) / "first.fcgen" if args.generator else None)


def compare(args, archive):
    times = {"native": [], "scala": []}
    if archive:
        times["reuse"] = []
    phases = {k: [] for k in times}
    digests = set()
    for run in range(args.runs):
        # Keep the two cold builds adjacent, alternating first position.
        order = ["scala", "native"] if run % 2 else ["native", "scala"]
        for mode in order + (["reuse"] if archive else []):
            with tempfile.TemporaryDirectory(dir=args.out.parent.absolute()) as tmp:
                wall, digest, measurements = sample(Path(tmp), mode, archive)
                phases[mode].append(measurements)
                times[mode].append(wall)
                digests.add(digest)
                if len(digests) != 1:
                    raise RuntimeError("Mismatched systems. Refusing to report a speedup.")
        medians = {k: statistics.median(v) for k, v in times.items()}
        report = {"design": "64 Large BOOM v4 tiles on the native platform", "sha256": digest,
                  "seconds": times, "median_seconds": medians,
                  "speedup": medians["scala"] / medians["native"],
                  "target_seconds_100x": medians["scala"] / 100,
                  "median_phase_seconds": {
                      k: {phase: statistics.median(m[phase] for m in samples)
                          for phase in samples[0]} for k, samples in phases.items()}}
        if archive:
            report.update(
                generator_sha256=hashlib.sha256(archive.read_bytes()).hexdigest(),
                spec=str(SPEC.relative_to(ROOT)),
                scope=("Native includes source extraction, fc compile-generator and fc elaborate. "
                       "Scala recompiles and elaborates the tile on the same native platform. "
                       "Reuse runs fc elaborate against the first archive separately after each pair. "
                       "All include linked import, Lean and publication. Installed compilers excluded."),
            )
        print(json.dumps(report), flush=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
