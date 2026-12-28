#!/usr/bin/env python3
"""Run a trusted, local job.json outside the Formal Chisel checkout.

Keep child output and artifacts private. This is a placement and logging
helper, not a sandbox for untrusted inputs, tools, or host processes.
"""

import hashlib
import json
import os
import re
import resource
import subprocess
import sys
import tempfile
import traceback
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key in job")
    return obj


def input_path(root, value, *, directory=False):
    require(isinstance(value, str), "expected a relative path")
    relative = Path(value)
    require(relative.parts and not relative.is_absolute() and ".." not in relative.parts,
            "inputs must be relative to the private root")
    path = root
    for part in relative.parts:
        path /= part
        require(not path.is_symlink(), "symlink in input path")
    require(path.is_dir() if directory else path.is_file(), f"missing input {relative}")
    return path


def input_files(root, values, suffixes):
    require(isinstance(values, list) and values, "expected a nonempty list of files")
    files = [input_path(root, value) for value in values]
    require(all(p.suffix in suffixes for p in files), "unexpected input type")
    require(len(files) == len(set(files)), "duplicate input")
    return files


def check_product(product):
    manifest = json.loads((product / "manifest.json").read_text())
    rtl, proofs = manifest["rtl"], manifest["lean"]
    require(rtl and proofs and rtl == (product / "filelist.f").read_text().splitlines(),
            "missing proofs or inconsistent file order")
    hashes = manifest["sha256"]
    require({"filelist.f", "product.json", *rtl, *proofs} <= hashes.keys(),
            "incomplete product manifest")
    for name, digest in hashes.items():
        with input_path(product, name).open("rb") as source:
            require(hashlib.file_digest(source, "sha256").hexdigest() == digest,
                    f"product hash mismatch for {name}")


def private_root(repo):
    raw = Path(os.environ["FC_PRIVATE_ROOT"])
    require(raw.is_absolute() and not raw.is_symlink(), "expected an absolute private directory")
    root = raw.resolve(strict=True)
    info = root.stat()
    require(root.is_dir() and info.st_uid == os.getuid() and not info.st_mode & 0o077,
            "private root must be owner-only")
    # Compare directory identities so case aliases on macOS cannot place a
    # run under the public checkout.
    require(not any(repo.samefile(p) for p in (root, *root.parents))
            and not any(root.samefile(p) for p in repo.parents),
            "private root must be separate from the checkout")
    return root


def run(repo, root, work, tmp, log):
    # Use the local toolchain. Drop inherited tool, Python, profiling and
    # license overrides. No install, shell, build hook or downloader here.
    env = {
        "HOME": str(tmp), "TMPDIR": str(tmp), "TMP": str(tmp), "TEMP": str(tmp),
        "XDG_CACHE_HOME": str(tmp), "PYTHONDONTWRITEBYTECODE": "1", "PYTHONNOUSERSITE": "1",
        "PATH": str(Path(sys.executable).parent) + os.pathsep + os.defpath,
    }
    fc = repo / "target/release/fc"
    checker = repo / ".tools/cold/check-sv"

    def invoke(*args):
        subprocess.run(args, cwd=work, env=env, stdin=subprocess.DEVNULL,
                       stdout=log, stderr=subprocess.STDOUT, check=True)

    job = json.loads(input_path(root, "job.json").read_text(), object_pairs_hook=unique)
    require(isinstance(job, dict), "job must be an object")
    modes = job.keys() & {"sources", "upstream", "generator", "rtl"}
    require(len(modes) == 1, "select exactly one job type")
    mode = modes.pop()
    allowed = {"sources": {"top", "specs"},
               "upstream": {"peripheral", "fabric", "cpuAdapters", "specs"},
               "generator": {"specs"}, "rtl": {"top"}}
    require(job.keys() <= allowed[mode] | {mode}, "unexpected job field")
    if mode in ("sources", "rtl"):
        top = job["top"]
        require(isinstance(top, str) and re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", top),
                "expected a simple top name")
    if mode == "rtl":
        invoke(checker, top, *input_files(root, job["rtl"], {".v", ".sv"}))
        return "RTL import only"

    specs = input_files(root, job["specs"], {".json", ".yaml", ".yml"}) if "specs" in job else []
    if mode == "generator":
        require(specs, "generator reuse requires a specification")
        archive = input_path(root, job["generator"])
    else:
        extra = []
        if mode == "upstream":
            top = "ChipyardSystem"
            if job["upstream"] == "@pinned":
                upstream = repo / ".tools/upstream"
            else:
                upstream = input_path(root, job["upstream"], directory=True)
                # HardFloat includes internal symlinks. Keep their targets
                # inside the approved tree, even in a local fork.
                for folder, dirs, files in os.walk(upstream, onerror=raise_walk_error):
                    for name in dirs + files:
                        path = Path(folder) / name
                        if path.is_symlink():
                            require(path.resolve(strict=True).is_relative_to(upstream),
                                    "link outside upstream source tree")
                        require(path.is_dir() or path.is_file(), "special file in upstream tree")
            sources = [upstream]
            if "cpuAdapters" in job:
                # Always supply an absolute local descriptor. No downloader
                # presets are reachable from a private job. Resolve the
                # referenced files here as well as in the archive compiler.
                for desc in input_files(root, job["cpuAdapters"], {".json"}):
                    cpu = json.loads(desc.read_text(), object_pairs_hook=unique)
                    if "rtl" in cpu:
                        input_files(desc.parent, cpu["rtl"], {".v", ".sv"})
                    if "generator" in cpu:
                        input_path(desc.parent, cpu["generator"])
                    extra.extend(["--cpu-adapter", desc])
            for flag in ("peripheral", "fabric"):
                if flag in job:
                    extra.extend(["--" + flag, input_path(root, job[flag])])
        else:
            require(top != "ChipyardSystem", "select the upstream job type for systems")
            sources = input_files(root, job["sources"], {".scala"})
        archive = work / "generator.fcgen"
        invoke(fc, "compile-generator", "--top", top, "--sources", *sources,
               "--output", archive, *extra)
    invoke(fc, "inspect-generator", archive)
    for index, spec in enumerate(specs, 1):
        product = work / f"product-{index}"
        invoke(fc, "elaborate", archive, "--spec", spec, "--out", product,
               "--emit", "systemverilog", "--verify", "lean4")
        check_product(product)
    return "RTL import, Lean 4 and manifest checks" if specs else "generator compilation only"


def raise_walk_error(error):
    raise error


def main():
    if len(sys.argv) != 1:
        print("Run without arguments from Formal Chisel with FC_PRIVATE_ROOT set to the "
              "private directory containing job.json.")
        return 0 if sys.argv[1:] in (["-h"], ["--help"]) else 2
    os.umask(0o077)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    repo = Path.cwd().resolve()
    require((repo / "cold/chipyard/generator.py").is_file(), "run from Formal Chisel")
    root = private_root(repo)
    work = Path(tempfile.mkdtemp(prefix="run-", dir=root))
    with (work / "private.log").open("x") as log:
        try:
            with tempfile.TemporaryDirectory(dir=work) as tmp:
                status = run(repo, root, work, Path(tmp), log)
        except Exception:  # noqa: BLE001 - all tool diagnostics belong in the private log
            traceback.print_exc(file=log)
            print(f"FAIL {work.name} (private log available)")
            return 1
    print(f"PASS {work.name} ({status})")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:  # noqa: BLE001 - setup errors can include private paths
        print("FAIL setup (check checkout, FC_PRIVATE_ROOT and private directory permissions)")
        sys.exit(2)
