#!/usr/bin/env python3
"""Prepare a specific public Chisel elaboration for reuse as a BOOM tile.

Only the pinned benchmark is accepted. This is a one-time importer for a
known snapshot, not a general FIRRTL parser. The original is never edited.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

REV = "4a0d6d3b84346255214e856e8c8291d5389b11ce"
URL = f"https://raw.githubusercontent.com/opencompl/circt-sfc-experiments/{REV}/chipyard_tars/LargeBoomV4Config.tar.gz"
ARCHIVE_SHA = "97ac2f30e54bb0dd323df709ac749ca00002074e8594db176dd189113de560b5"
SOURCE_SHA = "0b92a0be83f1bdfc761d1e6ff7874fa9bd010f97ea5eb2913eda9ce640d43105"
BASE = "chipyard.harness.TestHarness.LargeBoomV4Config"


def extract_tile(source):
    prefix, body = source.split(b"]]\n  module ", 1)
    annos = json.loads(prefix.split(b"%[", 1)[1] + b"]")
    body = b"  module " + body
    declarations = list(re.finditer(rb"^  (?:ext)?module (\w+) :", body, re.M))
    modules = {}
    for i, match in enumerate(declarations):
        end = declarations[i + 1].start() if i + 1 < len(declarations) else len(body)
        modules[match[1].decode()] = body[match.start():end]
    if len(modules) != 1789:
        raise ValueError("Unexpected module declarations")
    active, pending = set(), ["BoomTile"]
    while pending:
        name = pending.pop()
        if name in active:
            continue
        active.add(name)
        pending.extend(m[1].decode() for m in re.finditer(
            rb"^ +inst \w+ of (\w+)", modules[name], re.M))

    # Preserve reachable physical black boxes, don't-touch, inline and
    # deduplication directives. Enum and decode metadata refer to the old top.
    kept = []
    for attr in annos:
        if attr["class"].startswith("chisel3."):
            continue
        match = re.match(r"^~?TestHarness[.|](\w+)", attr["target"])
        if not match:
            raise ValueError(f"Unexpected annotation target {attr['target']}")
        if match[1] in active:
            attr["target"] = attr["target"].replace("TestHarness", "BoomTile", 1)
            kept.append(attr)

    def edit(module, old, new):
        if module not in active or modules[module].count(old) != 1:
            raise ValueError(f"Unexpected {module} structure at {old!r}")
        modules[module] = modules[module].replace(old, new)

    # Preserve the synchronous reset of the original harness. The single-tile
    # elaboration has a one-bit ID. Widen its dedicated connection all the
    # way from the TileLink wrapper to the mhartid CSR before CIRCT lowers it.
    edit("BoomTile", b"input reset : Reset", b"input reset : UInt<1>")
    for module, fields in {
        "BoomTile": ["flip hartid_in", "wire hartIdSinkNodeIn", "wire hartidIn", "wire hartidOut"],
        "BundleBridgeNexus_UInt1": ["flip in", "out", "wire nodeIn", "wire nodeOut"],
        "BoomCore": ["flip hartid"],
        "CSRFile": ["flip hartid"],
    }.items():
        for field in fields:
            edit(module, f"{field} : UInt<1>".encode(), f"{field} : UInt<10>".encode())

    header = b"FIRRTL version 3.3.0\ncircuit BoomTile :%[" + json.dumps(kept).encode() + b"]\n"
    return header + b"".join(data for name, data in modules.items() if name in active)


def publish(path, data):
    if path.exists():
        if path.read_bytes() == data:
            return
        raise ValueError(f"Refusing to replace a different file at {path}")
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        f.write(data)
    Path(f.name).replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="use a local copy instead of downloading")
    parser.add_argument("--out", type=Path, default=Path("build/inputs"))
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    archive = args.archive or args.out / "LargeBoomV4Config.tar.gz"
    if not args.archive and not archive.exists():
        binary = subprocess.check_output(["curl", "--retry", "3", "-fsSL", "--proto", "=https", URL])
        if hashlib.sha256(binary).hexdigest() != ARCHIVE_SHA:
            raise ValueError("Download checksum mismatch")
        publish(archive, binary)
    if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE_SHA:
        raise ValueError("Archive checksum mismatch")
    with tarfile.open(archive) as tar:
        source = tar.extractfile(f"{BASE}/{BASE}.fir").read()
    if hashlib.sha256(source).hexdigest() != SOURCE_SHA:
        raise ValueError("FIRRTL checksum mismatch")
    publish(args.out / "LargeBoomV4Config.fir", source)
    publish(args.out / "LargeBoomTile.fir", extract_tile(source))
    print(f"Prepared full harness and reusable BOOM tile in {args.out}")


if __name__ == "__main__":
    main()
