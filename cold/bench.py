#!/usr/bin/env python3
"""Compare fresh 64-tile BOOM elaboration, CIRCT, linking and Lean in new processes."""

import argparse
import hashlib
import json
import math
import os
import platform
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median

import prepare

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".tools"
FC = ROOT / "target/release/fc"
BASE = "jvm_firrtl_release"
JVM_DIRECT = "jvm_direct_fast"
STAGES = ("elaborate_ms", "circt_ms", "link_ms", "lean_ms")
COLD = ROOT / "cold"
BOOTSTRAP = COLD / "prepare.py"


def native_digest(hybrid):
    """Hash only generator inputs used by the requested frontend."""
    files = [COLD / "sdk.sh"]
    if hybrid:
        files.extend([COLD / "prepare.py", COLD / "chisel-sources.lock"])
    for folder in ("native", "direct", "boom", "meta"):
        if folder == "boom" and hybrid:
            continue
        files.extend(
            sorted(
                path
                for path in (COLD / folder).rglob("*")
                if path.suffix in (".nch", ".scala", ".json", ".cpp", ".h", ".inc", ".sh")
            )
        )
    files.extend(
        [COLD / "sources.lock", COLD / "src/main/scala/Elaborate.scala", ROOT / "formal/Diplomacy.lean"]
    )
    digest = hashlib.sha256()
    for path in files:
        digest.update(str(path.relative_to(ROOT)).encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def check_tools():
    for tool, folder in (("chisel", "native"), ("direct", "direct")):
        binary = TOOLS / "cold" / tool
        sources = [p for p in (COLD / folder).glob("*") if p.suffix in (".cpp", ".h", ".inc", ".sh")]
        if folder == "native":
            sources.extend(p for p in (COLD / "meta").glob("*") if p.suffix in (".h", ".cpp", ".inc"))
        if folder == "direct":
            sources.append(COLD / "sdk.sh")
        if not binary.is_file() or any(
            source.stat().st_mtime_ns > binary.stat().st_mtime_ns for source in sources if source.is_file()
        ):
            raise SystemExit(f"{tool} is missing or stale. Run make cold-tools.")


def versions(*, reference=True):
    def version(cmd):
        return subprocess.check_output(
            [cmd, "--version"], cwd=ROOT, text=True, stderr=subprocess.STDOUT
        ).strip()

    result = {}
    if reference:
        java = Path((TOOLS / "cold/java").read_text().strip())
        result["java"] = version(java)
    result["fc"] = version(FC)
    result["direct_sdk_sha256"] = (TOOLS / "direct/.sdk-sha256").read_text().strip()
    if platform.system() == "Darwin":
        linked = subprocess.check_output(["otool", "-L", TOOLS / "cold/direct"], text=True)
        result["direct_allocator"] = next(
            (Path(line.split()[0]).name for line in linked.splitlines() if "libjemalloc" in line), "system"
        )
    result["cxx"] = version(os.environ.get("CXX", "c++")).splitlines()[0]
    for package, tool in [("circt", "firtool"), ("circt", "circt-verilog"), ("lean", "lean")]:
        local = TOOLS / package / "bin" / tool
        var = tool.upper().replace("-", "_")
        result[tool] = version(os.environ.get(var, local if local.is_file() else tool))
    if not reference:
        return result
    for line in (ROOT / "cold/maven.lock").read_text().splitlines():
        jar = Path(line.split()[1])
        if jar.name.startswith(("scala-compiler-", "chisel_")):
            result[jar.parent.parent.name] = jar.parent.name
    return result


def compile_tool(folder):
    begin = time.perf_counter()
    subprocess.run([COLD / folder / "build.sh"], cwd=ROOT, stdout=sys.stderr, check=True)
    return folder, time.perf_counter() - begin


def invoke(case, out, from_source, rebuild_tools=False):
    frontend, ir, profile = case.split("_")
    cmd = [FC, "cold", "--frontend", frontend, "--ir", ir, "--profile", profile, "--out", out]
    setup_seconds = {}
    start = time.perf_counter_ns()
    if from_source and frontend == "jvm":
        subprocess.run([sys.executable, BOOTSTRAP, "--force"], cwd=ROOT, stdout=sys.stderr, check=True)
    if from_source and frontend == "hybrid":
        # Unpack independently in a fresh location. The native side must not
        # access any source directory installed by the reference compiler.
        root = out.parent / "sources"
        begin = time.perf_counter()
        prepare.sources(root, native=True)
        setup_seconds["extract"] = time.perf_counter() - begin
        cmd.extend(["--upstream", root])
    if rebuild_tools and frontend != "jvm":
        # Match make -j hybrid-tools. The two builds have distinct scratch
        # directories and binaries. Wait for both before launching fc.
        with ThreadPoolExecutor(max_workers=2) as workers:
            setup_seconds.update(workers.map(compile_tool, ("native", "direct")))
    ready = time.perf_counter_ns()
    run = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, check=False)
    wall = (time.perf_counter_ns() - start) / 1_000_000
    if run.returncode or "cache hit" in (run.stdout + run.stderr).lower():
        raise SystemExit(f"Invalid cold build for {case}\n{run.stdout}\n{run.stderr}")

    # Reading metrics and comparing the artifacts are outside the timed subprocess.
    data = json.loads((out / "metrics.json").read_text())
    if (data["frontend"], data["ir"], data["profile"], data["cores"]) != (frontend, ir, profile, 64):
        raise SystemExit(f"Unexpected build configuration for {case}")
    if any(not math.isfinite(data[k]) or data[k] <= 0 for k in STAGES):
        raise SystemExit(f"Missing or invalid stage times for {case}")
    if len(data["input_digest"]) != 64 or data["input_bytes"] <= 0:
        raise SystemExit(f"Missing elaborated circuit fingerprint for {case}")
    source = {k: data[k] for k in ("input_digest", "input_bytes")}
    identity = {}
    for name in ("BoomCluster.sv", "HartId.lean"):
        content = (out / name).read_bytes()
        if not content:
            raise SystemExit(f"Empty {name} for {case}")
        identity[name + "_sha256"] = hashlib.sha256(content).hexdigest()
    if not data.get("lean_parallel"):
        raise SystemExit("Expected concurrent Lean verification. Rebuild fc.")
    if frontend != "jvm" and data.get("heap_args"):
        raise SystemExit("Unexpected VM options in the native source build. Rebuild fc.")
    sample = {
        "case": case,
        "heap_args": data.get("heap_args", []),
        "wall_ms": wall,
        **{k: data[k] for k in STAGES},
    }
    if frontend == "hybrid":
        proof = (out / "Diplomacy.lean").read_bytes()
        negotiation = (out / "negotiation.json").read_bytes()
        report = json.loads(negotiation)
        if (
            data.get("diplomacy_lean_ms", 0) <= 0
            or not proof
            or report["design"]["config"]["numTiles"] != 64
            or report.get("frontend") != "hybrid"
            or len(set(report["generatedClasses"])) != 192
            or report["portedClassCount"] != 0
            or report["portedClasses"]
        ):
            raise SystemExit("Missing source negotiation or proof")
        sample.update(
            {
                "diplomacy_lean_ms": data["diplomacy_lean_ms"],
                "Diplomacy.lean_sha256": hashlib.sha256(proof).hexdigest(),
                "negotiation_sha256": hashlib.sha256(negotiation).hexdigest(),
                "generated_classes": len(report["generatedClasses"]),
                "ported_classes": report["portedClassCount"],
            }
        )
    if ir == "direct":
        sample["shared_modules"] = data["direct"]["shared_modules"]
        for key in ("mlir_ms", "passes_ms"):
            value = data["direct"][key]
            if not math.isfinite(value) or value <= 0:
                raise SystemExit(f"Invalid {key} for {case}")
            sample[key] = value
    if from_source:
        if frontend == "jvm":
            setup_seconds = json.loads((TOOLS / "cold/setup-jvm.json").read_text())
        # The native generator reads and compiles its source inside fc cold.
        sample["prepare_ms"] = (ready - start) / 1_000_000 if setup_seconds else 0
        sample["setup_seconds"] = setup_seconds
    return sample, identity, source, data["flags"]


def within_round_speedups(samples, fastest):
    """Pair the runs within each rotation, including slow samples on either path."""
    cases = list(dict.fromkeys(sample["case"] for sample in samples))
    ratios = {case: [] for case in cases if case != fastest}
    for start in range(0, len(samples), len(cases)):
        row = {s["case"]: s["wall_ms"] for s in samples[start : start + len(cases)]}
        if len(row) != len(cases):
            raise ValueError("incomplete benchmark round")
        for case, values in ratios.items():
            values.append(row[case] / row[fastest])
    return {
        f"{case}_over_{fastest}": {"ratios": values, "median": median(values)}
        for case, values in ratios.items()
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=3, help="samples per case (default 3)")
    parser.add_argument(
        "--hybrid",
        action="store_true",
        help="evaluate upstream CDE, negotiate the graph and compile the pinned Large BOOM modules",
    )
    parser.add_argument(
        "--from-source",
        action="store_true",
        help="also compile the Scala reference from scratch on each sample",
    )
    parser.add_argument(
        "--match-backend",
        action="store_true",
        help="include a second clean Scala control using the same direct fast CIRCT backend",
    )
    parser.add_argument(
        "--rebuild-tools",
        action="store_true",
        help="imply --from-source and also rebuild both native C++ tools per sample",
    )
    parser.add_argument("--json", type=Path, default=Path("build/cold/timings.json"))
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")

    if args.rebuild_tools:
        args.from_source = True
    if args.match_backend and not args.from_source:
        parser.error("--match-backend is for clean builds. Prepared builds already include JVM direct.")
    fingerprint = {"jvm": prepare.input_digest(), "native": native_digest(args.hybrid)}
    engine = "hybrid" if args.hybrid else "native"
    fastest = f"{engine}_direct_fast"
    stock = f"{engine}_direct_stock"
    cases = (BASE, JVM_DIRECT, stock, fastest)
    if args.from_source:
        cases = (BASE, JVM_DIRECT, fastest) if args.match_backend else (BASE, fastest)
    if args.hybrid and not args.from_source:
        subprocess.run(
            [sys.executable, BOOTSTRAP, "--native-sources"], cwd=ROOT, check=True, stdout=sys.stderr
        )
    proofs = {}
    if args.rebuild_tools:
        subprocess.run([COLD / "sdk.sh"], cwd=ROOT, stdout=sys.stderr, check=True)
    else:
        check_tools()
    if args.from_source:
        subprocess.run([sys.executable, BOOTSTRAP, "--fetch-only"], cwd=ROOT, stdout=sys.stderr, check=True)
    else:
        stamp = TOOLS / "cold/jvm.inputs"
        if not stamp.is_file() or stamp.read_text().strip() != fingerprint["jvm"]:
            raise SystemExit("Reference generator is missing or stale. Run python3 cold/prepare.py.")

    samples, profiles, inputs, reference = [], {}, {}, None
    with tempfile.TemporaryDirectory(prefix="fc-cold-") as tmp:
        sv = Path(tmp) / "BoomCluster.sv"
        for i in range(args.runs):
            offset = i % len(cases)
            for case in cases[offset:] + cases[:offset]:
                print(f"Round {i + 1}/{args.runs}  {case}", file=sys.stderr, flush=True)
                with tempfile.TemporaryDirectory(dir=tmp) as work:
                    out = Path(work) / "out"
                    sample, identity, source, flags = invoke(case, out, args.from_source, args.rebuild_tools)
                    _, ir, profile = case.split("_")
                    if inputs.setdefault(ir, source) != source:
                        raise SystemExit(f"Input changed within {ir} in round {i + 1}")
                    if reference is None:
                        reference = identity
                        (out / sv.name).replace(sv)
                    if identity != reference:
                        diff = [k for k in identity if identity[k] != reference[k]]
                        raise SystemExit(f"Unmatched outputs for {case} in round {i + 1}: {diff}")
                    profile = f"{ir}_{profile}"
                    if profiles.setdefault(profile, flags) != flags:
                        raise SystemExit(f"CIRCT flags changed within profile {profile}")
                    if case.startswith("hybrid_"):
                        for key in ["Diplomacy.lean_sha256", "negotiation_sha256"]:
                            if proofs.setdefault(key, sample[key]) != sample[key]:
                                raise SystemExit(f"Unstable {key}")
                    samples.append(sample)
                    print(f"  {sample['wall_ms']:.1f} ms", file=sys.stderr)
        if JVM_DIRECT not in cases:
            # The timed Scala reference uses textual FIRRTL. Check the binary
            # event digest against Chisel as well, after all timed invocations.
            print("Checking Chisel direct events outside timings", file=sys.stderr, flush=True)
            _, identity, source, _ = invoke(JVM_DIRECT, Path(tmp) / "jvm-direct", False)
            if identity != reference or source != inputs["direct"]:
                raise SystemExit("Scala and native direct events, RTL or Lean proofs differ")
        subprocess.run(
            [sys.executable, ROOT / "tests/boom.py", "--cores", "64", "--sv", sv],
            cwd=ROOT,
            stdout=sys.stderr,
            check=True,
        )

    if fingerprint != {"jvm": prepare.input_digest(), "native": native_digest(args.hybrid)}:
        raise SystemExit("Generator inputs changed during the benchmark")
    stages = ("prepare_ms", *STAGES) if args.from_source else STAGES
    medians = {}
    for case in cases:
        keys = (*stages, "mlir_ms", "passes_ms") if "_direct_" in case else stages
        medians[case] = {
            key: median(s[key] for s in samples if s["case"] == case) for key in ("wall_ms", *keys)
        }
    baseline = medians[BASE]["wall_ms"]
    native = medians[fastest]["wall_ms"]
    speedup = {
        case + "_over_" + fastest: medians[case]["wall_ms"] / native for case in cases if case != fastest
    }
    if not args.from_source:
        speedup["direct_stock_over_fast_passes_only"] = (
            medians[stock]["passes_ms"] / medians[fastest]["passes_ms"]
        )
    report = {
        "jvm_free_frontend": engine,
        "design": "Large BOOM v4",
        "cores": 64,
        "machine": platform.platform(),
        "tools": versions(),
        "runs_per_case": args.runs,
        "method": "Fresh process and output directory per run, no warmups, OS caches retained. "
        "Wall time includes native source compilation within fc, elaboration, CIRCT, linking and Lean. Lean overlaps CIRCT on both paths. "
        "Downloads and independent SV and digest checks excluded. "
        + ("Clean Scala compilation included. " if args.from_source else "Precompiled JVM classes. ")
        + (
            "Native C++ compilers rebuilt concurrently per sample. Tool durations overlap."
            if args.rebuild_tools
            else "Native C++ compilers preinstalled."
        ),
        "workload": "One homogeneous Large BOOM tile definition, 64 independent TileLink instances. "
        "The reference uses the upstream general-purpose Scala Chisel generator. "
        + (
            "Hybrid runs use the pinned upstream sources, a configuration-specific native frontend, "
            "source-derived interface types and annotations. The entire legacy port is excluded. "
            "They also verify TileLink ID separation and address decoding in Lean."
            if args.hybrid
            else "Native builds use the specialized source port in cold/boom. One-time migration is excluded."
        ),
        "generator_inputs_sha256": fingerprint,
        "sources": {
            name: rev
            for name, _, rev, _ in (
                line.split() for line in (ROOT / "cold/sources.lock").read_text().splitlines()
            )
        },
        "circt_profiles": profiles,
        "inputs_by_ir": inputs,
        "identical_outputs": reference,
        "sv_elaboration_check": "passed",
        "samples": samples,
        "medians": medians,
        "speedup": speedup,
        "within_round_speedup": within_round_speedups(samples, fastest),
        "target_100x": {"max_native_wall_ms": baseline / 100, "met": native <= baseline / 100},
    }
    if not args.from_source:
        report["setup_seconds"] = json.loads((TOOLS / "cold/setup-jvm.json").read_text())
    args.json.parent.mkdir(parents=True, exist_ok=True)
    rendered = json.dumps(report, indent=2, allow_nan=False)
    args.json.write_text(rendered + "\n")
    print(rendered)


if __name__ == "__main__":
    main()
