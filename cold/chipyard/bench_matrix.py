# /// script
# requires-python = ">=3.11"
# dependencies = ["PyYAML==6.0.3"]
# ///
"""Four independent BOOM-64 cold builds per round, three matched comparisons."""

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

import bench_system as bench
import native_system as system
from build_usage import measure, summarize

from build import lean, publish

ROOT = bench.ROOT
MODES = ("native", "scala", "native_lean", "scala_lean")
PAIRS = {
    "generation": ("native", "scala"),
    "verified": ("native_lean", "scala_lean"),
    "replacement": ("native_lean", "scala"),
}


def scala_sources(out):
    # Run the reference compiler unmodified, but give each worker its own
    # .tools/cold. --force never replaces another build's sources or classes.
    cold = out / "cold"
    cold.mkdir()
    shutil.copyfile(ROOT / "cold/prepare.py", cold / "prepare.py")
    for name in ("src", "maven.lock", "sources.lock", "chisel-sources.lock"):
        (cold / name).symlink_to(ROOT / "cold" / name)
    tools = out / ".tools"
    tools.mkdir()
    for name in ("scala", "source"):
        (tools / name).symlink_to(ROOT / ".tools" / name)
    subprocess.run([sys.executable, cold / "prepare.py", "--force"], cwd=out, check=True)
    local = tools / "cold"
    for name in ("chisel", "direct", "check-sv"):
        (local / name).symlink_to(system.TOOLS / name)
    system.TOOLS = local  # This process performs exactly one build.
    return local / bench.prepare.SOURCE_DIR.relative_to(bench.prepare.GEN)


def worker(out, mode):
    if mode == "native_lean":
        # Include public fc compile-generator and fc elaborate, as in bench-generators.
        bench.generator_worker(out, "native", None)
        return
    start = time.perf_counter()
    phases = {}
    rtl = out / "new"
    rtl.mkdir()
    if mode == "native":
        # Only the benchmark can create a disposable RTL-only product.
        # The public CLI always verifies its published systems.
        import generator
        import yaml

        archive = bench.compile_archive(out, phases)
        assets = out / "inputs"
        assets.mkdir()
        meta = generator.read_generator(archive, assets)
        spec = yaml.safe_load(bench.SPEC.read_bytes())
        if meta["top"] != generator.SYSTEM or set(spec) != {"system"}:
            raise ValueError("Expected a ChipyardSystem specification")
        product = generator.Product(spec["system"], assets, rtl)
        if product.tiles != ["boom"] * 64:
            raise ValueError("Expected 64 Large BOOM tiles")
        options = {"product": product}
    else:
        options = {"upstream": scala_sources(out), "scala_tile": True}
        phases["prepare"] = time.perf_counter() - start
    ready = time.perf_counter()
    if mode == "scala_lean":
        top = system.verified_build(rtl, "boom", 64, {}, lean, **options)
    else:
        top = system.build(rtl, "boom", 64, {}, **options)
        system.check_rtl(rtl, top)
    publish(rtl, out / "result", "boom", 64, top, "benchmark-" + mode)
    phases["build_and_publish"] = time.perf_counter() - ready
    (out / "phases.json").write_text(json.dumps(phases))


def inspect(out, mode):
    result = out / "result"
    info = json.loads((result / "manifest.json").read_bytes())
    if (info["core"], info["harts"], info["top"]) != ("boom", 64, "NativeSystem"):
        raise RuntimeError("Expected a 64-hart BOOM system")
    if "BoomTile.sv" not in info["rtl"] or info["rtl"] != (result / "filelist.f").read_text().splitlines():
        raise RuntimeError("Wrong BOOM file list")
    hashes = {"hardware": bench.digest_files(result, info, bench.hardware_files(info))}
    if mode.endswith("_lean"):
        hashes["verified"] = bench.system_digest(result)
    elif info["lean"] or any(result.glob("*.lean")) or any(result.glob("*.olean")):
        raise RuntimeError("Unexpected Lean files in generation-only build")
    if mode.startswith("native"):
        hashes["archive"] = hashlib.sha256((out / "cold.fcgen").read_bytes()).hexdigest()
        hashes["cde"] = bench.digest_files(result, info, ["cde.json"])
    return hashes, sorted(info["lean"])


def sample(out, mode):
    env = bench.worker_environment(out, scala=mode.startswith("scala"), verify=mode.endswith("_lean"))
    usage = measure([sys.executable, Path(__file__).resolve(), "--worker", mode, "--out", out],
                    env=env, cwd=ROOT)
    if (out / "forbidden").exists():
        raise RuntimeError("A blocked tool was launched")
    hashes, proofs = inspect(out, mode)
    print(f"{mode} {usage['wall_seconds']:.3f} s, {usage['cpu_seconds']:.3f} CPU-s, "
          f"{usage['peak_rss_bytes'] / 2**20:.1f} MiB peak RSS, {len(proofs)} Lean files", flush=True)
    return usage, hashes, proofs, json.loads((out / "phases.json").read_bytes())


def report(samples):
    counts = {len(samples[key]) for key in MODES}
    if len(counts) != 1 or 0 in counts:
        raise ValueError("Incomplete benchmark round")
    summary = summarize(samples)
    del summary["goals"]
    pairs = {}
    for name, (native, scala) in PAIRS.items():
        goals = summarize({"native": samples[native], "scala": samples[scala]})["goals"]
        pairs[name] = {"native": native, "scala": scala, "goals": goals}
    summary["comparisons"] = pairs
    return summary


def round_order(i):
    # Balanced over four rounds. Each build occupies each position once,
    # and every ordered pair of adjacent builds occurs exactly once.
    return [MODES[(i + offset) % 4] for offset in (0, 1, 3, 2)]


def compare(rounds, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    samples = {key: [] for key in MODES}
    phases = {key: [] for key in MODES}
    orders, digests, obligations = [], {}, []
    for i in range(rounds):
        order = round_order(i)
        orders.append(order)
        for mode in order:
            with tempfile.TemporaryDirectory() as tmp:
                usage, hashes, proofs, times = sample(Path(tmp), mode)
            for key, value in hashes.items():
                if digests.setdefault(key, value) != value:
                    raise RuntimeError(f"Mismatched {key} in {mode}. Refusing comparison.")
            if proofs:
                if obligations and obligations != proofs:
                    raise RuntimeError("Mismatched proof obligations")
                obligations = proofs
            samples[mode].append(usage)
            phases[mode].append(times)
    data = report(samples)
    if "FC_LEAN_ELAB_ASYNC" in os.environ:
        data["lean_elab_async"] = os.environ["FC_LEAN_ELAB_ASYNC"]
    data.update(
        spec=str(bench.SPEC.relative_to(ROOT)), spec_sha256=hashlib.sha256(bench.SPEC.read_bytes()).hexdigest(),
        sha256=digests, orders=orders, proofs=obligations,
        lean_module_workers=system.lean_workers(), lean_num_threads=os.getenv("LEAN_NUM_THREADS"),
        median_phase_seconds={
            key: {p: statistics.median(t[p] for t in rows) for p in rows[0]}
            for key, rows in phases.items()
        },
        scope="Fresh sources, generator compilation, elaboration, shared native platform, direct CIRCT, "
              "linked check and publication. Only _lean modes check fresh Lean proofs. "
              "No archive reuse, simulation, Sail suite, tool installation or compiler bootstrap.",
    )
    dest.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps(data["comparisons"], indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--out", type=Path, default=ROOT / "build/chipyard/bench-matrix.json")
    parser.add_argument("--worker", choices=MODES, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        return worker(args.out.resolve(), args.worker)
    if args.rounds < 1:
        parser.error("expected a positive round count")
    compare(args.rounds, args.out.resolve())


if __name__ == "__main__":
    main()
