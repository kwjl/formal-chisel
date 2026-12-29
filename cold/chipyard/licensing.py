"""Deterministic, flat notice bundle for Chipyard products and generator archives."""
import csv
import hashlib
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
INDEX = ROOT / "third_party/licenses/index.tsv"
BUNDLE = "FC-LICENSES.txt"
LIMIT = 4 << 20


def bundle(cores=(), inherited=(), extra=None):
    # Conservative base also covers standalone modules derived from BOOM/Rocket.
    selected = {"boom", "hardfloat", "rocket-chip", "cde", "chipyard", "testchipip",
                "rocket-chip-blocks", "rocket-chip-inclusive-cache"}
    paths = ["LICENSE", "NOTICE", "cold/direct/LICENSE.circt", "cold/boom-licenses/README.md",
             "cold/boom-licenses/Chisel.LICENSE", "cold/boom-licenses/BOOM-notices.txt",
             "cold/boom-licenses/HardFloat-notices.txt", "cold/chipyard/boom3/BOOM-notices.txt"]
    cores = set(cores)
    if "vexii" in cores:
        selected.update(("VexiiRiscv", "vexiiriscv", "SpinalHDL"))
    if any(c.startswith("sodor") for c in cores):
        selected.add("riscv-sodor")
    if "ibex" in cores:
        selected.update(("ibex", "ibex-wrapper"))
    if "cva6" in cores:
        selected.add("cva6")
    data = bytearray(b"Formal Chisel | conservative attribution inventory, not release clearance.\n"
                     b"Apache-2.0 covers original project work only. Check all supplied IP separately.\n")
    if cores.intersection({"shuttle", "shuttle3", "cva6"}):
        data.extend(b"REVIEW REQUIRED: check for Shuttle or CVA6 wrapper content before redistribution.\n")
        paths.insert(0, "third_party/licenses/UNRESOLVED.md")

    def append(label, content):
        if len(content) > LIMIT or len(data) + len(content) + len(label.encode()) + 20 > LIMIT:
            raise ValueError("oversized license bundle")
        data.extend(f"\n--- {label} ---\n".encode())
        data.extend(content)

    documents = {p: (ROOT / p).read_bytes() for p in paths}
    with INDEX.open() as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            component, src, path = (row[k] for k in ("component", "upstream_path", "preserved_path"))
            if component not in selected and not (component.startswith("cva6-") and "cva6" in selected):
                continue
            if path == "-" or "/" in src or (component == "SpinalHDL" and src != "LICENSE_lib"):
                continue
            content = (ROOT / path).read_bytes()
            if hashlib.sha256(content).hexdigest() != row["sha256"]:
                raise ValueError(f"license checksum mismatch for {path}")
            documents[path] = content
            data.extend(f"{component}@{row['revision']} {src} -> {path}\n".encode())
    for path, content in documents.items():
        append(path, content)
    if extra:
        with Path(extra).open("rb") as stream:
            append("Supplied notices", stream.read(LIMIT + 1))
    for content in dict.fromkeys(inherited):
        append("Included generator notices", content)
    if len(data) > LIMIT:
        raise ValueError("oversized license bundle")
    return bytes(data)


def supplied():
    return os.environ.get("FC_EXTRA_NOTICES")
