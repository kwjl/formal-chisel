#!/usr/bin/env python3
"""Compare fresh native and Scala Chisel RocketTile elaborations."""

import argparse
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from io import BytesIO
from pathlib import Path

import rocket_oracle

ROOT = rocket_oracle.ROOT


def check(ok, message):
    if not ok:
        raise SystemExit(message)


@dataclass
class Module:
    kind: int
    ports: bytes
    body: bytes
    children: list


class Events:
    """Walk DirectEvents.scala's FCB1 stream, keeping raw port and body bytes."""

    def __init__(self, path):
        data = path.read_bytes()
        self.f = BytesIO(data)
        check(self.f.read(4) == b"FCB1", f"Not a direct circuit: {path}")
        self.top = self.text()
        self.annotations = json.loads(self.text())
        self.modules = {}
        for _ in range(self.word()):
            kind = self.byte()
            name = self.text()
            check(name not in self.modules, f"Duplicate module {name}")
            start = self.f.tell()
            self.fields()
            mid = self.f.tell()
            children = []
            if kind == 1:
                length = self.word()
                end = self.f.tell() + length
                while self.f.tell() < end:
                    self.statement(children)
                check(self.f.tell() == end, f"Malformed body in {name}")
            else:
                check(kind in (2, 3), f"Unknown module kind {kind}")
                self.text()
                for _ in range(self.word()):
                    self.text()
                    self.byte()
                    self.text()
            self.modules[name] = Module(kind, data[start:mid], data[mid : self.f.tell()], children)
        check(not self.f.read(), "Unexpected bytes after last module")

    def word(self):
        return struct.unpack(">I", self.f.read(4))[0]

    def byte(self):
        return self.f.read(1)[0]

    def text(self):
        return self.f.read(self.word()).decode()

    def fields(self):
        for _ in range(self.word()):
            self.text()
            self.byte()
            self.typ()

    def typ(self):
        tag = self.byte()
        if tag in (1, 2, 8):
            self.word()
        elif tag == 6:
            self.fields()
        elif tag in (7, 9):
            if tag == 7:
                self.word()
            self.typ()
        else:
            check(tag in (3, 4, 5), f"Unknown type {tag}")

    def expr(self):
        tag = self.byte()
        if tag == 1:
            self.text()
        elif tag in (2, 3):
            self.expr()
            if tag == 2:
                self.text()
            else:
                self.word()
        elif tag in (4, 7):
            self.expr()
            self.expr()
            if tag == 7:
                self.expr()
        elif tag in (5, 6):
            self.word()
            self.text()
        elif tag == 8:
            self.text()
            for _ in range(self.word()):
                self.expr()
            self.f.seek(4 * self.word(), 1)
        else:
            raise ValueError(f"Unknown expression {tag}")

    def statement(self, children):
        tag = self.byte()
        if tag in (1, 2, 3, 9):
            self.text()
            self.typ()
            if tag in (2, 3):
                self.expr()
            if tag == 3:
                self.expr()
                self.expr()
            if tag == 9:
                self.word()
                self.byte()
                self.byte()
        elif tag == 4:
            children.append((self.text(), self.text()))
        elif tag in (5, 6, 7):
            if tag == 5:
                self.text()
            if tag == 6:
                self.expr()
            self.expr()
        elif tag == 8:
            self.expr()
            for _ in range(2):
                for _ in range(self.word()):
                    self.statement(children)
        elif tag in (10, 11, 12, 13):
            self.text()
            if tag in (10, 13):
                self.text()
            if tag == 10:
                self.byte()
            self.expr()
            self.expr()
            if tag == 13:
                self.expr()
                self.text()
            if tag == 11:
                self.text()
                for _ in range(self.word()):
                    self.expr()
            if tag == 12:
                self.word()
        else:
            check(tag == 14, f"Unknown statement {tag}")


# The general interpreter assigns its own temporary names and emits different
# statements. Exercise these modules in a paired simulation. For every other
# module, including black-box parameters, require exactly the same bytes.
INTERPRETED = {"BTB", "ShiftQueue", "Frontend", "IBuf", "Rocket"}


def compare_events(oracle, native):
    check(oracle.top == native.top == "RocketTile", "Wrong Rocket top level")
    check(oracle.annotations == native.annotations, "Rocket annotations changed")
    check(list(oracle.modules) == list(native.modules), "Rocket module names or order changed")
    check(INTERPRETED <= set(native.modules), "Missing interpreted modules")
    different = set()
    for name, expected in oracle.modules.items():
        observed = native.modules[name]
        check(expected.kind == observed.kind, f"{name} module kind changed")
        check(expected.ports == observed.ports, f"{name} port types, names or directions changed")
        check(expected.children == observed.children, f"{name} instance hierarchy changed")
        if expected.body != observed.body:
            different.add(name)
    check(different <= INTERPRETED, f"Unexpected changes to module bodies: {sorted(different - INTERPRETED)}")
    count = len(native.modules)
    print(
        f"PASS: all {count} Rocket module interfaces and instance links match Scala, "
        f"as do {len(native.annotations)} annotations and {count - len(different)} complete bodies"
    )
    if different:
        print(f"Bodies requiring RTL comparison: {', '.join(sorted(different))}")


def rtl(events):
    directory = events.parent / events.stem
    directory.mkdir()
    subprocess.run(
        [ROOT / ".tools/cold/direct", events, "icarus"],
        cwd=directory,
        check=True,
    )
    return directory


def native_build(work):
    schema = work / "schema"
    schema.mkdir()
    shutil.copyfile(ROOT / "cold/boom/Bundles.nch", schema / "Bundles.nch")
    events = work / "native.fcb"
    design = ROOT / "examples/RocketBoundary.scala"
    src = ROOT / ".tools/upstream"
    report = work / "native.json"
    env = dict(os.environ, JAVA_HOME=str(work / "absent"), CLASSPATH="", JDK_JAVA_OPTIONS="--invalid")
    subprocess.run(
        [
            ROOT / ".tools/cold/chisel",
            "--hybrid",
            src,
            design,
            schema,
            ROOT / "cold/meta/large.json",
            report,
            events,
        ],
        cwd=work,
        env=dict(env, PATH=str(work)),
        check=True,
    )
    graph = json.loads(report.read_text())
    check(
        graph["frontend"] == "hybrid" and not graph["portedClasses"] and graph["portedClassCount"] == 0,
        "Rocket used a linked port",
    )
    check(len(set(graph["generatedClasses"])) == 78, "Unexpected Rocket generator coverage")

    # Also exercise the public wrapper, its Lean obligations, and actual
    # SystemVerilog elaboration. No existing circuit is passed into fc.
    out = work / "cluster"
    subprocess.run(
        [
            ROOT / "target/release/fc",
            "cold",
            "--frontend",
            "hybrid",
            "--design",
            design,
            "--source",
            schema,
            "--out",
            out,
        ],
        cwd=work,
        env=env,
        check=True,
    )
    check(json.loads((out / "negotiation.json").read_text()) == graph, "Rocket negotiation changed")
    metrics = json.loads((out / "metrics.json").read_text())
    check(
        metrics["tile"] == "RocketTile"
        and metrics["cores"] == 64
        and not metrics["heap_args"]
        and metrics["ir"] == "direct"
        and metrics["input_bytes"] == events.stat().st_size,
        "Unexpected Rocket build inputs",
    )
    check(metrics["lean_ms"] > 0 and metrics["diplomacy_lean_ms"] > 0, "Rocket skipped Lean")
    check("tile_ids_unique" in (out / "HartId.lean").read_text(), "Missing hart ID proof")
    proof = (out / "Diplomacy.lean").read_text()
    check(
        "tilelink_ids (i : Fin 2) (j : Fin 1)" in proof and "tilelink_regions" in proof,
        "Missing Rocket negotiation proof",
    )
    subprocess.run(
        [sys.executable, ROOT / "tests/boom.py", "--tile", "rocket", "--sv", out / "RocketCluster.sv"],
        cwd=ROOT,
        check=True,
    )
    return events


def source_edits(work, clean):
    """Change independent expressions in a private copy, never the oracle inputs."""
    src = work / "sources"
    scala = src / "rocket-chip/src/main/scala/rocket"
    upstream = ROOT / ".tools/upstream"
    shutil.copytree(upstream / "rocket-chip/src", src / "rocket-chip/src")
    for project in ("boom", "hardfloat"):
        (src / project).symlink_to(upstream / project, target_is_directory=True)
    edited = work / "edited.fcb"
    report = work / "edited.json"
    cmd = [
        ROOT / ".tools/cold/chisel",
        "--hybrid",
        src,
        ROOT / "examples/RocketBoundary.scala",
        work / "schema",
        ROOT / "cold/meta/large.json",
        report,
        edited,
    ]

    def build(error=None):
        edited.unlink(missing_ok=True)
        result = subprocess.run(
            cmd,
            cwd=work,
            env=dict(os.environ, PATH=str(work)),
            text=True,
            capture_output=True,
            check=False,
        )
        if error:
            check(
                result.returncode != 0 and error in result.stderr and not edited.exists(),
                f"Expected rejection for {error}, got {result.stderr}",
            )
            return None
        check(result.returncode == 0, result.stderr)
        circuit = Events(edited)
        check(circuit.modules.keys() == clean.modules.keys(), "Edits changed the module set")
        return {key for key in circuit.modules if circuit.modules[key] != clean.modules[key]}

    def replace(name, before, after):
        file = scala / f"{name}.scala"
        source = file.read_text()
        check(source.count(before) == 1, f"Cannot apply {name} edit")
        file.write_text(source.replace(before, after))

    edits = [
        ("IDecode", "BEQ->       List(Y,N,N,Y", "BEQ->       List(Y,N,N,N"),
        ("PTW", "val hit = hits.orR && can_hit", "val hit = hits.orR || can_hit"),
        ("ICache", "io.resp.valid := s2_valid && s2_hit", "io.resp.valid := s2_valid || s2_hit"),
        ("TLB", "usingVM.B && io.ptw.resp.valid", "usingVM.B || io.ptw.resp.valid"),
        ("Breakpoint", "val r = en && bp.control.r", "val r = en && bp.control.w"),
    ]
    for edit in edits:
        replace(*edit)
    changed = build()
    expected = {"Rocket", "PTW", "ICache", "ITLB", "DTLB", "DTLB_1", "BreakpointUnit"}
    check(changed == expected, f"Unexpected response to Rocket source edits: {sorted(changed)}")
    for name, before, after in edits:
        replace(name, after, before)

    key = "nPTECacheEntries: Int = "
    replace("RocketCore", key + "8", key + "4")
    check(build() == {"PTW"}, "PTE cache parameter edit should affect only PTW")
    replace("RocketCore", key + "4", key + "3")
    build("unsupported Rocket PTE cache")
    replace("RocketCore", key + "3", key + "8")
    replace("IDecode", "BEQ->       List(Y,N", "BNE->       List(Y,N")
    build("duplicate IDecode pattern")
    print("PASS: source-driven Rocket ICache, TLBs, PTW, integer decode and breakpoint logic")


def main():
    import interpreter_sv

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prove", action="store_true", help="prove buffer RTL equivalence with Z3")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="fc-rocket-check-") as tmp:
        work = Path(tmp)
        native = native_build(work)
        reference = work / "reference.fcb"
        rocket_oracle.elaborate(reference)
        clean = Events(native)
        compare_events(Events(reference), clean)
        source_edits(work, clean)
        ref_dir, native_dir = rtl(reference), rtl(native)
        interpreter_sv.compare(ref_dir, native_dir, work / "sv-diff")
        if args.prove:
            interpreter_sv.prove_buffers(ref_dir, native_dir, work)


if __name__ == "__main__":
    main()
