#!/usr/bin/env python3
"""Compare fresh 64-tile BOOM elaboration, CIRCT, linking and Lean in new processes."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile
import time

import prepare

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".tools"
FC = ROOT / "target/release/fc"
BASE = "jvm_firrtl_release"
NATIVE = "native_direct_fast"
CASES = (BASE, "jvm_firrtl_fast", "native_firrtl_fast", "native_direct_stock",
         "jvm_direct_fast", NATIVE)
STAGES = ("elaborate_ms", "circt_ms", "link_ms", "lean_ms")


def versions():
    def version(cmd):
        return subprocess.check_output([cmd, "--version"], cwd=ROOT, text=True,
                                       stderr=subprocess.STDOUT).strip()

    java = Path((TOOLS / "cold/java").read_text().strip())
    result = {"java": version(java), "native_image": version(java.with_name("native-image")),
              "fc": version(FC)}
    result["direct_sdk_sha256"] = (TOOLS / "direct/.sdk-sha256").read_text().strip()
    result["cxx"] = version(os.environ.get("CXX", "c++")).splitlines()[0]
    for package, tool in [("circt", "firtool"), ("circt", "circt-verilog"), ("lean", "lean")]:
        local = TOOLS / package / "bin" / tool
        var = tool.upper().replace("-", "_")
        result[tool] = version(os.environ.get(var, local if local.is_file() else tool))
    for line in (ROOT / "cold/maven.lock").read_text().splitlines():
        jar = Path(line.split()[1])
        if jar.name.startswith(("scala-compiler-", "chisel_")):
            result[jar.parent.parent.name] = jar.parent.name
    return result


def invoke(case, out, from_source):
    frontend, ir, profile = case.split("_")
    cmd = [FC, "cold", "--frontend", frontend, "--ir", ir, "--profile", profile, "--out", out]
    start = time.perf_counter_ns()
    if from_source:
        setup = [sys.executable, ROOT / "cold/prepare.py"]
        if frontend == "jvm":
            setup.append("--jvm-only")
        if ir == "direct":
            begin = time.perf_counter()
            subprocess.run([ROOT / "cold/direct/build.sh"], cwd=ROOT, stdout=sys.stderr, check=True)
            compile_seconds = time.perf_counter() - begin
        subprocess.run(setup, cwd=ROOT, stdout=sys.stderr, check=True)
    ready = time.perf_counter_ns()
    run = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True)
    wall = (time.perf_counter_ns() - start) / 1_000_000
    if run.returncode or "cache hit" in (run.stdout + run.stderr).lower():
        raise SystemExit(f"Invalid cold build for {case}\n{run.stdout}\n{run.stderr}")

    # Reading metrics and comparing the artifacts are outside the timed subprocess.
    data = json.loads((out / "metrics.json").read_text())
    if (data["frontend"], data["ir"], data["profile"], data["cores"]) != (frontend, ir, profile, 64):
        raise SystemExit(f"Unexpected build configuration for {case}")
    if any(not math.isfinite(data[k]) or data[k] <= 0 for k in STAGES):
        raise SystemExit(f"Missing or invalid stage times for {case}")
    if not data["input_digest"] or data["input_bytes"] <= 0:
        raise SystemExit(f"Missing elaborated circuit fingerprint for {case}")
    source = {k: data[k] for k in ("input_digest", "input_bytes")}
    identity = {}
    for name in ("BoomCluster.sv", "HartId.lean"):
        content = (out / name).read_bytes()
        if not content:
            raise SystemExit(f"Empty {name} for {case}")
        identity[name + "_sha256"] = hashlib.sha256(content).hexdigest()
    sample = {"case": case, "heap_args": data["heap_args"], "wall_ms": wall, **{k: data[k] for k in STAGES}}
    if ir == "direct":
        sample.update(data["direct"])
    if from_source:
        report = "setup-jvm.json" if frontend == "jvm" else "setup.json"
        sample["prepare_ms"] = (ready - start) / 1_000_000
        sample["setup_seconds"] = json.loads((TOOLS / "cold" / report).read_text())
        if ir == "direct":
            sample["setup_seconds"]["cpp_builder"] = compile_seconds
    return sample, identity, source, data["flags"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=3, help="samples per case (default 3)")
    parser.add_argument("--from-source", action="store_true",
                        help="time a clean compilation of the design generator for every sample")
    parser.add_argument("--json", type=Path, default=Path("build/cold/timings.json"))
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")

    fingerprint = prepare.input_digest()
    cases = (BASE, NATIVE) if args.from_source else CASES
    if args.from_source:
        subprocess.run([ROOT / "cold/sdk.sh"], cwd=ROOT, check=True)
        subprocess.run([sys.executable, ROOT / "cold/prepare.py", "--fetch-only"], cwd=ROOT, check=True)
    else:
        builder = TOOLS / "cold/direct"
        dependencies = [ROOT / "cold/sdk.sh", *(ROOT / "cold/direct").glob("*")]
        if not builder.is_file() or any(f.stat().st_mtime_ns > builder.stat().st_mtime_ns
                                        for f in dependencies):
            raise SystemExit("Direct builder is missing or stale. Run make direct-tools.")
        for frontend in ("native", "jvm"):
            stamp = TOOLS / "cold" / f"{frontend}.inputs"
            if not stamp.is_file() or stamp.read_text() != fingerprint:
                raise SystemExit("Generator inputs changed or missing. Run make cold-tools.")

    samples, profiles, inputs, reference = [], {}, {}, None
    with tempfile.TemporaryDirectory(prefix="fc-cold-") as tmp:
        sv = Path(tmp) / "BoomCluster.sv"
        for i in range(args.runs):
            # Rotate by a pair when comparing six cases across three rounds.
            offset = i * max(1, len(cases) // 3) % len(cases)
            for case in cases[offset:] + cases[:offset]:
                print(f"Round {i+1}/{args.runs}  {case}", file=sys.stderr, flush=True)
                with tempfile.TemporaryDirectory(dir=tmp) as work:
                    out = Path(work) / "out"
                    sample, identity, source, flags = invoke(case, out, args.from_source)
                    _, ir, profile = case.split("_")
                    if inputs.setdefault(ir, source) != source:
                        raise SystemExit(f"Input changed within {ir} in round {i+1}")
                    if reference is None:
                        reference = identity
                        (out / sv.name).replace(sv)
                    if identity != reference:
                        diff = [k for k in identity if identity[k] != reference[k]]
                        raise SystemExit(f"Unmatched outputs for {case} in round {i+1}: {diff}")
                    profile = f"{ir}_{profile}"
                    if profiles.setdefault(profile, flags) != flags:
                        raise SystemExit(f"CIRCT flags changed within profile {profile}")
                    samples.append(sample)
                    print(f"  {sample['wall_ms']:.1f} ms", file=sys.stderr)
        subprocess.run([sys.executable, ROOT / "tests/boom.py", "--cores", "64", "--sv", sv],
                       cwd=ROOT, stdout=sys.stderr, check=True)

    if fingerprint != prepare.input_digest():
        raise SystemExit("Generator inputs changed during the benchmark")
    stages = ("prepare_ms", *STAGES) if args.from_source else STAGES
    medians = {}
    for case in cases:
        keys = (*stages, "mlir_ms", "passes_ms") if "_direct_" in case else stages
        medians[case] = {key: median(s[key] for s in samples if s["case"] == case)
                         for key in ("wall_ms", *keys)}
    baseline = medians[BASE]["wall_ms"]
    native = medians[NATIVE]["wall_ms"]
    speedup = {case + "_over_native_direct_fast": medians[case]["wall_ms"] / native
               for case in cases if case != NATIVE}
    if not args.from_source:
        speedup["direct_stock_over_fast_passes_only"] = (
            medians["native_direct_stock"]["passes_ms"] / medians[NATIVE]["passes_ms"])
    report = {
        "design": "Large BOOM v4", "cores": 64, "machine": platform.platform(),
        "tools": versions(), "runs_per_case": args.runs,
        "method": "Fresh process and output directory per run, no warmups, OS caches retained. "
                  "Wall time includes elaboration, CIRCT, linking and Lean. SV check excluded. "
                  + ("Clean generator compilation included, downloads excluded." if args.from_source
                     else "Generator compilation excluded."),
        "generator_inputs_sha256": fingerprint,
        "sources": {name: rev for name, _, rev, _ in
                    (line.split() for line in (ROOT / "cold/sources.lock").read_text().splitlines())},
        "circt_profiles": profiles, "inputs_by_ir": inputs, "identical_outputs": reference, "sv_elaboration_check": "passed",
        "samples": samples, "medians": medians,
        "speedup": speedup,
        "target_100x": {"max_native_wall_ms": baseline / 100, "met": native <= baseline / 100},
    }
    if not args.from_source:
        report["setup_seconds"] = json.loads((TOOLS / "cold/setup.json").read_text())
    args.json.parent.mkdir(parents=True, exist_ok=True)
    rendered = json.dumps(report, indent=2, allow_nan=False)
    args.json.write_text(rendered + "\n")
    print(rendered)


if __name__ == "__main__":
    main()
