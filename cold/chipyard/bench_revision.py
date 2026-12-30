#!/usr/bin/env python3
"""Compare two independently built native checkouts on identical BOOM-64 hardware."""

import argparse
import hashlib
import json
import os
import platform
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def sample_revision(report):
    # Resolve the entire generator and verifier from this worker's checkout.
    # Never reuse imported modules from the outer benchmark process.
    path = Path.cwd() / "cold/chipyard"
    if not (path / "bench_system.py").is_file():
        raise RuntimeError(f"No system benchmark in {path}")
    sys.path.insert(0, str(path))
    from bench_system import SPEC, lean_workers, sample

    import build

    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)
        archive = path / "first.fcgen"
        _, product, phases, usage = sample(path, "native", archive)
        result = path / "result"
        manifest = json.loads((result / "manifest.json").read_bytes())
        if (manifest["core"], manifest["harts"], manifest["mode"]) != ("boom", 64, "generator-system"):
            raise RuntimeError("Expected the native BOOM-64 generator product")
        hardware = hashlib.sha256()
        for name in [*manifest["rtl"], "filelist.f", "bootrom.bin", "fabric.json",
                     "system.dtb", "system.dts", "cde.json"]:
            data = hashlib.sha256((result / name).read_bytes())
            if data.hexdigest() != manifest["sha256"][name]:
                raise RuntimeError(f"Manifest does not match {name}")
            hardware.update(name.encode() + b"\0" + data.digest())
        report.write_text(json.dumps({
            "spec_sha256": hashlib.sha256(SPEC.read_bytes()).hexdigest(),
            "hardware_sha256": hardware.hexdigest(),
            "system_sha256": product,
            "generator_sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
            "proofs": sorted(manifest["lean"]),
            "lean_workers": lean_workers(),
            "lean_modules": getattr(build, "module_mode", lambda: False)(),
            "phases": phases,
            "usage": usage,
        }))


def compare(rows, references=None):
    for key in ("spec_sha256", "hardware_sha256", "proofs", "lean_workers"):
        if any(row[key] != rows[0][key] for row in rows):
            raise RuntimeError(f"Builds disagree on {key}")
    medians = {}
    for version in dict.fromkeys(row["version"] for row in rows):
        group = [row for row in rows if row["version"] == version]
        for key in ("system_sha256", "generator_sha256"):
            if len({row[key] for row in group}) != 1:
                raise RuntimeError(f"{version} changed {key} between builds")
            # A binary copied between checkouts may still use templates from
            # its build directory. Equal RTL and equal filenames won't catch it.
            if references and version in references:
                field = "sha256" if key == "system_sha256" else key
                if group[0][key] != references[version][field]:
                    raise RuntimeError(f"{version} {key} disagrees with its generator report")
        medians[version] = {
            key: statistics.median(row["usage"][key] for row in group)
            for key in ("wall_seconds", "cpu_seconds", "peak_rss_bytes", "rss_byte_seconds")
        }
    return medians


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, help="separate checkout with its own release tools")
    parser.add_argument("--label", default="baseline")
    parser.add_argument("--baseline-report", type=Path, help="expected baseline bench-generators JSON")
    parser.add_argument("--current-report", type=Path, help="expected current bench-generators JSON")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        return sample_revision(args.out)
    if not args.baseline or args.baseline.resolve() == ROOT or args.label == "current":
        parser.error("use a separate --baseline directory and a distinct label")

    references = {name: json.loads(path.read_bytes()) for name, path in (
        (args.label, args.baseline_report), ("current", args.current_report)
    ) if path}
    rows = []
    for name in (args.label, "current", "current", args.label):
        checkout = ROOT if name == "current" else args.baseline.resolve()
        print(f"Cold build of {name}", flush=True)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "sample.json"
            subprocess.run([sys.executable, Path(__file__).resolve(), "--worker", "--out", path],
                           cwd=checkout, check=True)
            rows.append({"version": name, **json.loads(path.read_bytes())})
    medians = compare(rows, references)
    common = {k: rows[0][k] for k in ("spec_sha256", "hardware_sha256", "proofs", "lean_workers")}
    result = {
        "scope": "Fresh native generator, 64 Large BOOM v4 tiles, linked import, Lean and publication. "
                 "Identical spec, hardware and proof filenames. Proof contents can differ across revisions.",
        "host": platform.platform(),
        "logical_cpus": os.cpu_count(),
        "lean_num_threads": os.getenv("LEAN_NUM_THREADS"),
        "verified_against": {name: {k: report[k] for k in ("sha256", "generator_sha256")}
                             for name, report in references.items()},
        **common,
        "medians": medians,
        "runs": [{k: v for k, v in row.items() if k not in common} for row in rows],
    }
    args.out.parent.mkdir(exist_ok=True, parents=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(medians))


if __name__ == "__main__":
    main()
