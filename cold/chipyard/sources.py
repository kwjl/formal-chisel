"""Provision immutable, revision-pinned Chipyard source archives without a JDK."""

import hashlib
import os
import re
import shutil
import subprocess
import tarfile
import tempfile
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT / ".tools" / "chipyard"


def circt_verilog() -> str:
    installed = ROOT / ".tools/circt/bin/circt-verilog"
    binary = os.environ.get("CIRCT_VERILOG") or (str(installed) if installed.is_file() else "circt-verilog")
    path = shutil.which(binary)
    if not path:
        raise FileNotFoundError(f"Cannot run {binary}. Run make bootstrap or set CIRCT_VERILOG.")
    return str(Path(path).absolute())


# Only the original archives persist across invocations. Never compile from
# a mutable shared checkout, even on a warm source cache.
_trees = []


@cache
def source(name: str, repo: str, rev: str, digest: str) -> Path:
    """Extract a verified source tree once per process."""
    if not (re.fullmatch(r"[\w.-]+", name) and re.fullmatch(r"[\w.-]+/[\w.-]+", repo)
            and re.fullmatch(r"[a-f0-9]{40}", rev) and re.fullmatch(r"[a-f0-9]{64}", digest)):
        raise ValueError(f"Invalid source pin for {name}")
    key = f"{name}-{rev}"
    archive = CACHE / "archives" / f"{key}.tgz"
    archive.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".prepare-", dir=CACHE) as tmp:
        data = archive if archive.is_file() else Path(tmp) / "source.tgz"
        if data != archive:
            url = f"https://codeload.github.com/{repo}/tar.gz/{rev}"
            subprocess.run(["curl", "-fsSL", "--proto", "=https", "--retry", "3", "-o", data, url], check=True)
        with data.open("rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                raise ValueError(f"Bad checksum for {archive.name}")
        if data != archive:
            data.replace(archive)
    tree = tempfile.TemporaryDirectory(prefix=f".{name}-", dir=CACHE)
    _trees.append(tree)
    unpack = Path(tree.name)
    with tarfile.open(archive) as tar:
        tar.extractall(unpack, filter="data")
    roots = list(unpack.iterdir())
    if len(roots) != 1 or not roots[0].is_dir() or roots[0].is_symlink():
        raise ValueError(f"Unexpected archive layout for {name}")
    return roots[0]
