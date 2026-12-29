"""Check committed source snapshots or a named generator/RTL release. Never publish."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import licensing

PRIVATE = re.compile(rb"(?m)^\s*(?:package\s+(?:shuttle|cva6)\b|(?:module|class|object|trait|case class)\s+(?:Shuttle\w*|CVA6CoreBlackbox|CVA6Tile|WithNCVA6Cores)\b)")
BLOCKED = {"shuttle", "shuttle3", "cva6", "cva6-wrapper"}
ARTIFACTS = {".fcgen", ".fcb", ".fir", ".ir", ".jar", ".class", ".so", ".dylib", ".o", ".a",
             ".zip", ".tar", ".tgz", ".gz", ".xz", ".zst", ".bundle", ".patch", ".diff", ".olean"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fingerprints(base):
    return {line.split()[0] for name in ("cold/chipyard/shuttle/ports.lock", "third_party/licenses/external.sha256")
            for line in (base / name).read_text().splitlines()}


def check_source(base):
    forbidden = fingerprints(base)
    for name in ("LICENSE", "NOTICE", "LICENSING.md", "cold/direct/LICENSE.circt",
                 "cold/boom-licenses/BOOM-notices.txt", "cold/boom-licenses/HardFloat-notices.txt",
                 "cold/boom-licenses/Chisel.LICENSE", "cold/chipyard/boom3/BOOM-notices.txt",
                 "third_party/licenses/UNRESOLVED.md"):
        require((base / name).read_bytes().strip(), f"missing {name}")
    require(digest((base / "LICENSE").read_bytes()) ==
            "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
            "unexpected Apache-2.0 license text")
    indexed = set()
    with (base / "third_party/licenses/index.tsv").open() as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            name = row["preserved_path"]
            indexed.add((row["component"], row["revision"]))
            if name == "-":
                require(row["component"] in {"diplomacy", "cva6-register_interface", "cva6-wrapper",
                                             "shuttle", "cva6"}, f"unreviewed license gap: {row}")
                continue
            require((base / name).resolve().is_relative_to(base.resolve()), "invalid license path")
            require(digest((base / name).read_bytes()) == row["sha256"], f"changed license: {name}")
    for lock in ("cold/sources.lock", "cold/chipyard/system.lock"):
        for line in (base / lock).read_text().splitlines():
            name, repo, revision, checksum = line.split()
            require((name, revision) in indexed, f"unreviewed pin: {repo}@{revision}")
            if name in BLOCKED:
                forbidden.add(checksum)
    for path in base.rglob("*"):
        rel = path.relative_to(base)
        require(not path.is_symlink(), f"symlink in release: {rel}")
        require(not set(rel.parts).intersection({".git", ".tools", "target", "build", ".fc-cache", "__pycache__"}),
                f"private or generated path: {rel}")
        if path.is_dir():
            continue
        content = path.read_bytes()
        require(path.suffix.lower() not in ARTIFACTS and b"\0" not in content, f"binary or archive: {rel}")
        require(not str(rel).startswith(("cold/chipyard/shuttle/src/", "cold/meta/shuttle.",
                                         "cold/chipyard/cva6-wrapper/")), f"external path: {rel}")
        require(digest(content) not in forbidden and not PRIVATE.search(content), f"external IP: {rel}")


def check_product(path):
    import generator
    if path.is_dir():
        require(all(f.is_file() and not f.is_symlink() for f in path.iterdir()), "expected flat RTL product")
        meta = json.loads((path / "manifest.json").read_text())
        require(meta["builder"] == "formal-chisel/chipyard" and meta["core"].lower() not in BLOCKED,
                "external or unknown product")
        require({f.name for f in path.iterdir()} == set(meta["sha256"]) | {"manifest.json"},
                "unlisted or missing product file")
        require(meta["rtl"] and set(meta["rtl"]) <= set(meta["sha256"]), "invalid RTL list")
        def read(name):
            return (path / name).read_bytes()
    else:
        meta = generator.read_generator(path)
        require(meta["format"] == generator.FORMAT, "recompile legacy generator before release")
        with zipfile.ZipFile(path) as z:
            return check_payload(meta, z.read)
    check_payload(meta, read)


def check_payload(meta, read):
    require(licensing.BUNDLE in meta["sha256"], "missing notice bundle")
    bundle = read(licensing.BUNDLE)
    require(b"REVIEW REQUIRED" not in bundle, "unresolved upstream notices")
    core = meta.get("core", "").lower()
    # Standalone products know the selected core. Reusable generators may
    # include Ibex even if the particular configuration never uses it.
    options = [[core]] if meta.get("mode") in {"native", "native-systems", "systems"} else [[], ["ibex"]]
    require(any(bundle.startswith(licensing.bundle(names)) for names in options),
            "unrecognized or stale notice inventory")
    forbidden = fingerprints(ROOT)
    for name, checksum in meta["sha256"].items():
        data = read(name)
        require(digest(data) == checksum, f"checksum mismatch: {name}")
        require(checksum not in forbidden and not PRIVATE.search(data), f"external IP: {name}")
        if name.endswith((".ir", ".sv", ".v", ".json")):
            require(not re.search(rb"Shuttle(?:Tile|Core|DCache)|CVA6CoreBlackbox|CoherentCVA6", data),
                    f"external core in {name}")


def snapshot(output):
    if output:
        output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent if output else None) as tmp:
        archive = Path(tmp) / "public.tar.gz"
        subprocess.run(["git", "archive", "--format=tar.gz", "--prefix=formal-chisel/",
                        "-o", str(archive.resolve()), "HEAD"], cwd=ROOT, check=True)
        with tarfile.open(archive) as t:
            require(all(m.isfile() or m.isdir() for m in t), "non-regular archive entry")
            t.extractall(tmp, filter="data")
        check_source(Path(tmp) / "formal-chisel")
        if output:
            os.replace(archive, output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--output", type=Path, help="write checked HEAD as a history-free tar.gz")
    group.add_argument("--product", type=Path, help="check a .fcgen or Chipyard product directory")
    args = parser.parse_args()
    try:
        if args.product:
            check_product(args.product)
        else:
            snapshot(args.output)
    except (ValueError, OSError, KeyError, zipfile.BadZipFile) as e:
        raise SystemExit(f"Release rejected: {e}")
    print("PASS release license checks:", args.product or args.output or "committed source")
