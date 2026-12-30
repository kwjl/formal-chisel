#!/usr/bin/env python3
"""Attribute CPU by module for one separate verified BOOM64 generator reuse."""

import json
import os
import sys
from pathlib import Path


def record(directory, args):
    # Spawn the pinned binary directly. Avoid loading the generator or
    # benchmark code in every short-lived Lean worker.
    compiler = os.environ["FC_PROFILE_COMPILER"]
    pid = os.posix_spawn(compiler, [compiler, *args], os.environ)
    _, status, usage = os.wait4(pid, 0)
    if status:
        sys.exit(os.waitstatus_to_exitcode(status))
    row = {
        "module": Path(args[-1]).name,
        "cpu_seconds": usage.ru_utime + usage.ru_stime,
        "max_rss_bytes": usage.ru_maxrss * (1024 if sys.platform == "linux" else 1),
        "exported": "-o" in args,
    }
    with (directory / (row["module"] + ".json")).open("x") as log:
        json.dump(row, log)


def collect(expected, rows):
    if sorted(expected) != sorted(row["module"] for row in rows):
        raise ValueError("Missing, duplicated or unexpected Lean process")
    return sorted(rows, key=lambda row: -row["cpu_seconds"])


def main():
    import argparse
    import hashlib
    import platform
    import tempfile

    from bench_system import DRIVER, ROOT, SPEC, system_digest, worker_environment
    from build_usage import measure

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--reference", type=Path, default=ROOT / "build/chipyard/bench-generators.json")
    cli.add_argument("--archive", type=Path, default=ROOT / "build/generators/chipyard.fcgen")
    cli.add_argument("--out", type=Path, default=ROOT / "build/chipyard/lean-cpu.json")
    args = cli.parse_args()
    ref = json.loads(args.reference.read_bytes())
    resources = ref["resources"]
    archive = args.archive.resolve()
    if hashlib.sha256(archive.read_bytes()).hexdigest() != ref["generator_sha256"]:
        cli.error("generator archive differs from the reference")
    modern = resources.get("lean_modules", False)
    compiler = ROOT / (".tools/sail/lean/bin/lean" if modern else ".tools/lean/bin/lean")
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        result, log = tmp / "result", tmp / "usage"
        log.mkdir()
        env = worker_environment(tmp, scala=False)
        env.update(LEAN=str(Path(__file__).resolve()), FC_PROFILE_DIRECTORY=str(log),
                   FC_BACKEND=ref.get("backend", {}).get("requested", "fast"),
                   FC_PROFILE_COMPILER=str(compiler), FC_LEAN_MODULES=str(int(modern)),
                   FC_LEAN_JOBS=str(resources["lean_module_workers"]))
        if resources["lean_num_threads"] is None:
            env.pop("LEAN_NUM_THREADS", None)
        else:
            env["LEAN_NUM_THREADS"] = resources["lean_num_threads"]
        usage = measure([DRIVER, "elaborate", archive, "--spec", SPEC, "--out", result],
                        env=env, cwd=ROOT)
        if (tmp / "forbidden").exists() or system_digest(result) != ref["sha256"]:
            raise RuntimeError("Forbidden tool or changed product in Lean profile")
        if "backend" in ref and json.loads((result / "backend.json").read_bytes()) != ref["backend"]:
            raise RuntimeError("Native backend decisions changed in Lean profile")
        proofs = json.loads((result / "manifest.json").read_bytes())["lean"]
        rows = collect(proofs, [json.loads(p.read_bytes()) for p in log.glob("*.json")])
    report = {
        "scope": "One instrumented BOOM64 archive reuse. Extra wrapper overhead and concurrent host load. "
                 "CPU attribution only, separate from the matched cold builds.",
        "host": platform.platform(),
        "generator_sha256": ref["generator_sha256"],
        "sha256": ref["sha256"],
        "lean_module_workers": resources["lean_module_workers"],
        "lean_num_threads": resources["lean_num_threads"],
        "lean_modules": modern,
        "total_cpu_seconds": usage["cpu_seconds"],
        "lean_cpu_seconds": sum(row["cpu_seconds"] for row in rows),
        "modules": rows,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Lean used {report['lean_cpu_seconds']:.2f} of {report['total_cpu_seconds']:.2f} CPU seconds")


if __name__ == "__main__":
    if "FC_PROFILE_DIRECTORY" in os.environ:
        record(Path(os.environ["FC_PROFILE_DIRECTORY"]), sys.argv[1:])
    else:
        main()
