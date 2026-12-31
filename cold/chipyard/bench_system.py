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

from build_usage import measure, summarize
from native_system import (
    BOOM_PROOFS,
    BoomReset,
    CACHE_PROOFS,
    FABRIC_PROOFS,
    ROOT,
    lean_workers,
    verified_build,
)

from build import lean, module_mode, publish

sys.path.insert(0, str(ROOT / "cold"))
import prepare

DRIVER = ROOT / "target/release/fc"
SPEC = ROOT / "examples/products/boom64.yaml"
RESET_SPEC = ROOT / "examples/products/boom64-reset.yaml"


def compile_archive(out, phases):
    start = time.perf_counter()
    sources = out / "sources"
    prepare.sources(sources, native=True)
    ready = time.perf_counter()
    archive = out / "cold.fcgen"
    subprocess.run([DRIVER, "compile-generator", "--sources", sources, "--top", "ChipyardSystem",
                    "--output", archive], cwd=ROOT, check=True)
    phases.update(prepare=ready - start, compile_generator=time.perf_counter() - ready)
    return archive


def generator_worker(out, mode, archive, *, deterministic=False):
    """Time the actual public CLI, including its spec parser and process launches."""
    phases = {}
    if mode == "native":
        archive = compile_archive(out, phases)
    start = time.perf_counter()
    spec = RESET_SPEC if deterministic else SPEC
    subprocess.run([DRIVER, "elaborate", archive, "--spec", spec, "--out", out / "result"],
                   cwd=ROOT, check=True)
    phases["elaborate_lower_verify_publish"] = time.perf_counter() - start
    (out / "phases.json").write_text(json.dumps(phases))


def worker(out, scala, *, deterministic=False):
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
    backend = None
    if scala and os.getenv("FC_BACKEND") in ("hw-only", "hw-synth"):
        from generator import Backend
        backend = Backend(rtl, os.environ["FC_BACKEND"])
        if deterministic:
            backend.select_reset("deterministic")
    verified_build(rtl, "boom", 64, {}, lean, upstream=sources, scala_tile=scala, scala_backend=backend)
    if backend:
        backend.record()
    verified = time.perf_counter()
    publish(rtl, out / "result", "boom", 64, "NativeSystem", "native-systems")

    (out / "phases.json").write_text(json.dumps({
        "prepare": ready - start, "generate_lower_verify": verified - ready,
        "publish": time.perf_counter() - verified,
    }))


def worker_environment(out, *, scala, verify=True):
    env = os.environ.copy()
    blocked = [] if scala else ["java", "javac", "scalac", "scala", "native-image", "sbt", "firtool"]
    if not scala:
        env.update(JAVA_HOME=str(out / "absent"), CLASSPATH="", JDK_JAVA_OPTIONS="--fc-forbid-jvm")
    if not verify:
        blocked.extend(["lean", "lake"])
        env["LEAN"] = str(out / "deny/lean")
    if blocked:
        deny = out / "deny"
        deny.mkdir()
        for name in blocked:
            exe = deny / name
            exe.write_text('#!/bin/sh\necho "$0" >> "$FORBIDDEN"\nexit 99\n')
            exe.chmod(0o755)
        env.update(PATH=str(deny) + os.pathsep + env["PATH"], FORBIDDEN=str(out / "forbidden"))
    return env


def sample(out, mode, archive=None, *, deterministic=False):
    env = worker_environment(out, scala=mode == "scala")
    if archive and mode != "scala":
        env.setdefault("FC_BACKEND", "fast")
    command = [sys.executable, Path(__file__).resolve(), "--worker", mode, "--out", out]
    if archive:
        command.extend(["--archive", archive])
    if deterministic:
        command.append("--deterministic-reset")
    usage = measure(command, env=env, cwd=ROOT)
    elapsed = usage["wall_seconds"]
    if (out / "forbidden").exists():
        raise RuntimeError("JVM or firtool launch on native path")
    if archive and mode == "native":
        if archive.exists():
            if archive.read_bytes() != (out / "cold.fcgen").read_bytes():
                raise RuntimeError("Cold generator archives differ")
        else:
            shutil.copyfile(out / "cold.fcgen", archive)
    if archive and env.get("FC_BACKEND") == "hw-synth":
        digest = synthesis_digest(out / "result")
    else:
        digest = system_digest(out / "result")
    print(f"{mode} {elapsed:.3f} s, {usage['cpu_seconds']:.3f} CPU-s, "
          f"{usage['peak_rss_bytes'] / 2**20:.1f} MiB peak RSS", flush=True)
    return elapsed, digest, json.loads((out / "phases.json").read_text()), usage


def synthesis_digest(result):
    """A distinct comparison. Never substitute this for the full proof digest."""
    info = json.loads((result / "manifest.json").read_text())
    required = FABRIC_PROOFS | CACHE_PROOFS | {"Platform.lean"}
    proofs = sorted(path.name for path in result.glob("*.lean"))
    if (proofs != sorted(required) or sorted(info["lean"]) != proofs or info["harts"] != 64
            or info["core"] != "boom" or "BoomTile.sv" not in info["rtl"]):
        raise RuntimeError("Incomplete or incorrect native synthesis proof set")
    audit = json.loads((result / "backend.json").read_text())
    if (audit.get("requested") != "hw-synth" or set(audit["stages"]) != {"boom", "NativePlatform"}
            or not audit["stages"]["boom"].get("synthesis_only")
            or any(stage.get("backend") != "hw" or "fallback" in stage or "reference" in stage
                   for stage in audit["stages"].values())
            or audit.get("verification") != {"linked_import": True, "shared_fabric_and_wiring": True,
                                             "private_cache_and_core": False, "firrtl_equivalence": False}):
        raise RuntimeError("Incorrect native synthesis backend audit")
    return digest_files(result, info, [*hardware_files(info), "backend.json", *proofs])


def system_digest(result):
    info = json.loads((result / "manifest.json").read_text())
    # Include every RTL byte, file order, configuration graph, proof, ROM and DTB.
    # Frontend-specific generator reports deliberately have different formats.
    proofs = sorted(path.name for path in result.glob("*.lean"))
    required = FABRIC_PROOFS | CACHE_PROOFS | {"Platform.lean"}
    if "BoomTile.sv" in info["rtl"]:
        required |= BOOM_PROOFS
    if "RocketTile.sv" in info["rtl"]:
        required.add("RocketALU.lean")
    if "NativeAXI4TL.sv" in info["rtl"]:
        required.add("Bridge.lean")
    if proofs != sorted(info["lean"]) or not required <= set(proofs):
        raise RuntimeError("Incomplete Lean proof set or mismatch with platform manifest")
    proofs.remove("Platform.lean")  # Preserve the original digest order.
    return digest_files(result, info, [*hardware_files(info), "Platform.lean", *proofs])


def hardware_files(info):
    return [*info["rtl"], "filelist.f", "bootrom.bin", "fabric.json", "system.dtb", "system.dts"]


def digest_files(result, info, names):
    fingerprint = hashlib.sha256()
    for name in names:
        value = hashlib.sha256((result / name).read_bytes())
        if value.hexdigest() != info["sha256"][name]:
            raise RuntimeError("Manifest does not match " + name)
        fingerprint.update(name.encode() + b"\0" + value.digest())
    return fingerprint.hexdigest()


def backend_report(result, *, deterministic=False):
    """Keep the native capability decisions visible even when RTL matches."""
    manifest = json.loads((result / "manifest.json").read_bytes())
    digest_files(result, manifest, ["backend.json"])
    report = json.loads((result / "backend.json").read_bytes())
    requested = os.getenv("FC_BACKEND", "fast")
    if report["requested"] != requested or set(report["stages"]) != {"boom", "NativePlatform"}:
        raise RuntimeError("Missing or unexpected native backend selection")
    if deterministic:
        if (requested != "hw-only" or report.get("reset") != BoomReset.expected()
                or manifest["sha256"].get("BoomTile.sv") != BoomReset.LINKED
                or "BoomTile.sv" not in manifest["rtl"]):
            raise RuntimeError("Incorrect deterministic reset backend audit")
    elif "reset" in report:
        raise RuntimeError("Unexpected reset transformation in ordinary benchmark")
    if requested == "hw-only":
        if (not report["stages"]["boom"].get("synthesis_only")
                or any(stage.get("backend") != "hw" or {"proof", "fallback", "reference"} & stage.keys()
                       for stage in report["stages"].values())
                or manifest["harts"] != 64 or manifest["core"] != "boom"
                or set(manifest["lean"]) != FABRIC_PROOFS | CACHE_PROOFS | BOOM_PROOFS | {"Platform.lean"}):
            raise RuntimeError("Incorrect native full-proof audit")
        system_digest(result)
        return report
    if requested == "hw-synth":
        synthesis_digest(result)
        return report
    for stage in report["stages"].values():
        if requested == "auto":
            if stage["backend"] not in ("hw", "fast") or (stage["backend"] == "fast" and not stage.get("fallback")):
                raise RuntimeError("Unreported fallback on the native path")
        elif stage["backend"] != requested:
            raise RuntimeError("Unexpected fallback on the native path")
        if stage["backend"] == "hw" and stage.get("proof") not in manifest["lean"]:
            raise RuntimeError("Missing HW equivalence proof on the native path")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--generator", action="store_true", help="compare cold .fcgen builds and reuse")
    parser.add_argument("--deterministic-reset", action="store_true",
                        help="compare the deterministic reset spec on both hw-only frontends")
    parser.add_argument("--worker", choices=["native", "scala", "reuse"], help=argparse.SUPPRESS)
    parser.add_argument("--archive", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--out", type=Path, default=ROOT / "build/chipyard/bench-system.json")
    args = parser.parse_args()
    if args.deterministic_reset and (os.getenv("FC_BACKEND") != "hw-only" or
                                     not (args.archive if args.worker else args.generator)):
        parser.error("--deterministic-reset requires --generator and FC_BACKEND=hw-only")
    if args.worker:
        if args.archive and args.worker != "scala":
            generator_worker(args.out, args.worker, args.archive, deterministic=args.deterministic_reset)
        else:
            worker(args.out, args.worker == "scala", deterministic=args.deterministic_reset)
        return
    if os.getenv("FC_BACKEND") in ("hw-synth", "hw-only") and not args.generator:
        parser.error("native HW comparison requires --generator")
    if args.runs < 1:
        parser.error("expected a positive number of runs")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out.parent.absolute()) as tmp:
        compare(args, Path(tmp) / "first.fcgen" if args.generator else None)


def compare(args, archive):
    deterministic = args.deterministic_reset
    times = {"native": [], "scala": []}
    if archive:
        times["reuse"] = []
    phases = {k: [] for k in times}
    usage = {k: [] for k in times}
    digests = set()
    hardware = set()
    backend = None
    for run in range(args.runs):
        # Keep the two cold builds adjacent, alternating first position.
        order = ["scala", "native"] if run % 2 else ["native", "scala"]
        for mode in order + (["reuse"] if archive else []):
            with tempfile.TemporaryDirectory(dir=args.out.parent.absolute()) as tmp:
                wall, digest, measurements, resources = sample(Path(tmp), mode, archive,
                                                              deterministic=deterministic)
                if archive and (mode != "scala" or os.getenv("FC_BACKEND") == "hw-only"):
                    observed = backend_report(Path(tmp) / "result", deterministic=deterministic)
                    if backend is not None and observed != backend:
                        raise RuntimeError("Native backend decisions changed between runs")
                    backend = observed
                if archive and os.getenv("FC_BACKEND") in ("hw-only", "hw-synth"):
                    result = Path(tmp) / "result"
                    info = json.loads((result / "manifest.json").read_bytes())
                    hardware.add(digest_files(result, info, hardware_files(info)))
                    if len(hardware) != 1:
                        raise RuntimeError("Different hardware in matched synthesis benchmark")
                phases[mode].append(measurements)
                usage[mode].append(resources)
                times[mode].append(wall)
                digests.add(digest)
                if len(digests) != 1:
                    raise RuntimeError("Mismatched systems. Refusing to report a speedup.")
        medians = {k: statistics.median(v) for k, v in times.items()}
        report = {"design": "64 Large BOOM v4 tiles on the native platform", "sha256": digest,
                  "resources": dict(summarize(usage), lean_module_workers=lean_workers(),
                                    lean_num_threads=os.getenv("LEAN_NUM_THREADS"), lean_modules=module_mode()),
                  "seconds": times, "median_seconds": medians,
                  "speedup": medians["scala"] / medians["native"],
                  "target_seconds_100x": medians["scala"] / 100,
                  "median_phase_seconds": {
                      k: {phase: statistics.median(m[phase] for m in samples)
                          for phase in samples[0]} for k, samples in phases.items()}}
        if archive:
            report.update(
                backend=backend,
                generator_sha256=hashlib.sha256(archive.read_bytes()).hexdigest(),
                spec=str((RESET_SPEC if deterministic else SPEC).relative_to(ROOT)),
                scope=("Native includes source extraction, fc compile-generator and fc elaborate. "
                       "Scala recompiles and elaborates the tile with fast FIRRTL on the same native platform. "
                       "Reuse runs fc elaborate against the first archive separately after each pair. "
                       "All include linked import, fresh platform and RTL Lean checks and publication. "
                       "Installed compilers excluded."),
            )
        if backend and backend["requested"] == "hw-only":
            report["hardware_sha256"] = next(iter(hardware))
            report["scope"] = (
                "Both frontends use native HW/Comb/Seq, linked import and all 67 fresh Lean modules "
                "including the 41 BOOM private modules. Native includes source preparation, generator "
                "compilation and fc elaborate. Scala recompiles and elaborates the same BOOM tile. "
                "Archive reuse is separate. Installed toolchains and FIRRTL comparison excluded."
            )
            report["proofs"] = sorted(FABRIC_PROOFS | CACHE_PROOFS | BOOM_PROOFS | {"Platform.lean"})
            if deterministic:
                report["design"] += " with deterministic reset and per-lane SRAM validity"
                report["scope"] += (
                    " Both paths transform the fresh tile and check exact reapplication. "
                    "Tile-internal proofs cover the normal branch. Wiring and linked import use "
                    "the SRAM tile. Yosys inference, boot and paired trace checks are outside the timer."
                )
        if backend and backend["requested"] == "hw-synth":
            report["hardware_sha256"] = next(iter(hardware))
            report["scope"] = (
                "Both frontends use native HW/Comb/Seq, linked import and the same 26 shared Lean checks. "
                "The native clock includes source preparation, generator compilation and fc elaborate. "
                "Scala rebuilds and elaborates BOOM from source. Reuse is separate. "
                "No private BOOM proofs or FIRRTL comparison. Installed toolchains excluded."
            )
            report["proofs"] = sorted(FABRIC_PROOFS | CACHE_PROOFS | {"Platform.lean"})
        print(json.dumps(report["resources"]["goals"]), flush=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
