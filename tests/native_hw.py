"""Compare complete native HW and stock FIRRTL exports on fresh events."""

import argparse
import hashlib
import json
import platform
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from verify_rocket import Events

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import hw_equiv
from native_system import TOOLS, UPSTREAM, elaborate_tile

from build import lean

PRIORITY = """import chisel3._
class Priority extends Module {
  val io = IO(new Bundle {
    val a = Input(UInt(6.W))
    val b = Input(UInt(9.W))
    val first = Input(Bool())
    val second = Input(Bool())
    val x = Output(UInt(8.W))
    val y = Output(UInt(10.W))
    val z = Output(UInt(13.W))
    val r = Output(UInt(6.W))
  })
  val q = RegInit(3.U(8.W))
  when (io.first) { q := io.b }
  when (io.second) { q := io.a }
  io.x := q
  io.y := io.b +& io.a
  io.z := io.a << io.b(2, 0)
  io.r := io.a >> io.b
}
"""


def compare(root, top, events, *, sequential=False):
    root.mkdir()
    source = root / "input.fcb"
    source.write_bytes(events)
    for profile in ("release", "hw"):
        dest = root / profile
        dest.mkdir()
        cmd = [TOOLS / "direct", source, profile]
        if profile == "hw":
            cmd.append("--dump-hw")
        result = subprocess.run(cmd, cwd=dest, text=True, capture_output=True, check=False)
        if result.returncode:
            raise ValueError(f"{top} {profile}: {result.stderr[-1200:]}")
        if profile == "hw":
            assert json.loads(result.stdout)["backend"] == "hw"
            assert "hw.module" in result.stderr and "comb." in result.stderr
            assert "firrtl." not in result.stderr and "chirrtl." not in result.stderr
            if sequential:
                assert "seq.compreg" in result.stderr
    hw_equiv.prove(root / "hw", root / "release", top, root, lean)
    certificate = (root / "HWEquiv.lean").read_text()
    assert "theorem transition" in certificate and "theorem trace" in certificate
    print(f"PASS {root.name} output, next state and trace equivalence", flush=True)


def blob(name):
    return struct.pack(">I", len(name)) + name.encode()


def independent(events, name):
    # Preserve all ports and every body byte. A Reset input on an internal
    # Chisel module is abstract until wired to its parent. Specialize that
    # one input to synchronous reset identically for BOTH standalone tops.
    module = events.modules[name]
    assert module.kind == 1 and not module.children
    # A standalone root has no parent into which to inline. Reject anything
    # else targeting this leaf, including instance-specific constraints.
    for annotation in events.annotations:
        if name in annotation.get("target", ""):
            assert annotation == {"class": "firrtl.passes.InlineAnnotation",
                                  "target": f"{events.top}.{name}"}, annotation
    reset = blob("reset") + b"\x00\x04"
    ports = module.ports
    prefix = struct.pack(">I", 3) + blob("clock") + b"\x00\x03" + reset
    assert ports.startswith(prefix)
    sync = blob("reset") + b"\x00\x01" + struct.pack(">I", 1)
    return (b"FCB1" + blob(name) + blob("[]") + struct.pack(">I", 1) + b"\x01" +
            blob(name) + ports.replace(reset, sync, 1) + module.body)


def reject(root, events, expected):
    source = root / "reject.fcb"
    source.write_bytes(events)
    result = subprocess.run([TOOLS / "direct", source, "hw"], cwd=root,
                            capture_output=True, text=True, check=False)
    assert result.returncode and expected in result.stderr, result.stderr
    assert not (root / "filelist.f").exists()


def digest(directory):
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(directory.iterdir()) if p.suffix in (".sv", ".f")}


def timings(root, top):
    source = root / "input.fcb"
    fast = root / "fast"
    fast.mkdir()
    subprocess.run([TOOLS / "direct", source, "fast"], cwd=fast, check=True, capture_output=True)
    profiles = ("hw", "fast", "release")
    hashes = {p: digest(root / p) for p in profiles}
    if hashes["fast"] != hashes["release"]:
        hw_equiv.prove(root / "hw", fast, top, fast, lean)
    # New process and output directory for every sample. Exclude the MLIR
    # dump and run proof generation outside the lowering-only measurements.
    samples = {p: [] for p in profiles}
    for i in range(6):
        order = profiles[i % 3:] + profiles[:i % 3]
        for profile in order if i < 3 else reversed(order):
            with tempfile.TemporaryDirectory(dir=root) as tmp:
                start = time.perf_counter()
                subprocess.run([TOOLS / "direct", source, profile], cwd=tmp, check=True, capture_output=True)
                samples[profile].append(time.perf_counter() - start)
                assert digest(Path(tmp)) == hashes[profile]
    return {"seconds": samples, "median_seconds": {k: statistics.median(v) for k, v in samples.items()},
            "sha256": hashes, "events_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}


def run(root):
    (root / "Priority.scala").write_text(PRIORITY)
    events = root / "Priority.fcb"
    subprocess.run([TOOLS / "chisel", "--generate", events, "Priority", root / "Priority.scala"], check=True)
    designs = {root / "priority": "Priority"}
    compare(root / "priority", "Priority", events.read_bytes(), sequential=True)
    data = events.read_bytes()
    reject(root, data[:-1], "invalid sequence length")
    reject(root, data.replace(blob("[]"), blob("[{}]"), 1), "annotations")
    reject(root, data.replace(blob("reset") + b"\x00\x01" + struct.pack(">I", 1),
                              blob("reset") + b"\x00\x05", 1), "asynchronous reset")

    for tile, leaves in (
        ("boom", ["AMOALU", "Arbiter4_WritebackReq", "ForwardingAgeLogic", "Arbiter3_UInt5"]),
        ("rocket", ["AMOALU", "Arbiter4_DCacheDataReq", "Arbiter8_DCacheMetadataReq"]),
    ):
        directory = root / tile
        elaborate_tile(tile, 64, directory, root, UPSTREAM, False)
        design = Events(directory / "events.fcb")
        for name in leaves:
            path = root / f"{tile}-{name}"
            compare(path, name, independent(design, name))
            designs[path] = name
    return designs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="also time repeated standalone lowering")
    parser.add_argument("--proofs", type=Path, help="retain the checked Lean sources")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        designs = run(Path(tmp))
        if args.proofs:
            args.proofs.mkdir(parents=True, exist_ok=True)
            for path in designs:
                shutil.copyfile(path / "HWEquiv.lean", args.proofs / f"{path.name}.lean")
        if args.report:
            report = {"scope": "Standalone FCB1 to SV, six fresh processes per backend. "
                               "Excludes elaboration, linking and Lean. Synchronous reset at each leaf.",
                      "host": platform.platform(),
                      "designs": {p.name: timings(p, top) for p, top in designs.items()}}
            args.report.write_text(json.dumps(report, indent=2) + "\n")
