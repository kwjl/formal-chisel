"""Compare complete native HW and stock FIRRTL exports on fresh events."""

import argparse
import hashlib
import json
import platform
import re
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from types import SimpleNamespace

from verify_rocket import Events

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import hw_equiv
import generator
import native_system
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


def compare(root, top, events, *, sequential=False, backend="hw"):
    root.mkdir()
    source = root / "input.fcb"
    source.write_bytes(events)
    for profile in ("release", backend):
        dest = root / profile
        dest.mkdir()
        cmd = [TOOLS / "direct", source, profile]
        if profile == backend:
            cmd.append("--dump-hw")
        result = subprocess.run(cmd, cwd=dest, text=True, capture_output=True, check=False)
        if result.returncode:
            raise ValueError(f"{top} {profile}: {result.stderr[-1200:]}")
        if profile == backend:
            report = json.loads(result.stdout)
            assert report["backend"] == "hw" and not report["fallback"]
            assert "hw.module" in result.stderr and "comb." in result.stderr
            assert "firrtl." not in result.stderr and "chirrtl." not in result.stderr
            if sequential:
                assert "seq.compreg" in result.stderr
    hw_equiv.prove(root / backend, root / "release", top, root, lean)
    certificate = (root / "HWEquiv.lean").read_text()
    assert "theorem transition" in certificate and "theorem trace" in certificate
    print(f"PASS {root.name} output, next state and trace equivalence", flush=True)
    return report


def blob(name):
    return struct.pack(">I", len(name)) + name.encode()


def independent(events, name, *, hierarchy=False):
    # Preserve every body byte. A Reset input on an internal Chisel module
    # is abstract until wired to its parent. Specialize this one input to
    # synchronous reset identically for BOTH standalone designs.
    module = events.modules[name]
    assert module.kind == 1 and (hierarchy or not module.children)
    # Preserve child modules in the original definition order.
    # A duplicate instance of the same module needs only one definition.
    closure = set()
    work = [name]
    while work:
        unit = work.pop()
        if unit not in closure:
            closure.add(unit)
            child = events.modules[unit]
            assert child.kind == 1
            work.extend(ref for _, ref in child.children)
    sharing = set()
    if hierarchy:
        # Preserve the first identical definition from the original stream
        # as a sharing candidate. E.g. both E queues have identical payloads
        # despite their parents' different source ID widths. The duplicate
        # candidate has no parent to supply its reset, so make both copies
        # synchronous. Keep every original instance reference unchanged.
        first = {}
        for unit, child in events.modules.items():
            if child.kind == 1:
                first.setdefault((child.ports, child.body), unit)
        for unit in closure.copy() - {name}:
            child = events.modules[unit]
            original = first[child.ports, child.body]
            if original not in closure:
                sharing.update([original, unit])
        closure.update(sharing)
    # A standalone root has no parent into which to inline. Reject anything
    # else targeting this subtree, including instance-specific constraints.
    # Match whole names so e.g. an annotation for Foo_1 cannot alias Foo.
    for annotation in events.annotations:
        if closure.intersection(re.findall(r"[\w$]+", annotation.get("target", ""))):
            assert annotation == {"class": "firrtl.passes.InlineAnnotation",
                                  "target": f"{events.top}.{name}"}, annotation
    reset = blob("reset") + b"\x00\x04"
    prefix = struct.pack(">I", 3) + blob("clock") + b"\x00\x03" + reset

    def synchronous(ports):
        if ports.startswith(prefix):
            sync = blob("reset") + b"\x00\x01" + struct.pack(">I", 1)
            return ports.replace(reset, sync, 1)
        # Some floating point units are clockless RawModules.
        assert ports.startswith(struct.pack(">I", 1) + blob("io") + b"\x01\x06")
        return ports

    ports = synchronous(module.ports)
    children = b"".join(
        b"\x01" + blob(unit) + (synchronous(child.ports) if unit in sharing else child.ports) + child.body
        for unit, child in events.modules.items() if unit in closure and unit != name
    )
    return (b"FCB1" + blob(name) + blob("[]") + struct.pack(">I", len(closure)) + children + b"\x01" +
            blob(name) + ports + module.body)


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
    backend = "hw-graph" if (root / "hw-graph").is_dir() else "hw"
    profiles = (backend, "fast", "release")
    hashes = {p: digest(root / p) for p in profiles}
    if hashes["fast"] != hashes["release"]:
        hw_equiv.prove(root / backend, fast, top, fast, lean)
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


def platform64(root, boundary):
    # Exercise the compile-once generator, negotiated windows and the real
    # 64-hart DTB. Each invocation supplies its own boot data and cache size.
    assets = root / "assets"
    assets.mkdir()
    subprocess.run([TOOLS / "chisel", "--compile-module", assets / "NativePlatform.ir",
                    "NativePlatform", native_system.HERE / "NativePlatform.scala"], check=True)
    shutil.copyfile(native_system.HERE / "NativeMemory.sv", assets / "NativeMemory.sv")
    for count, lines in ((64, 1024), (2, 512)):
        out = root / f"platform{count}"
        out.mkdir()
        tiles = ["boom"] * count
        bus = native_system.negotiate(out, tiles, [boundary["endSourceId"]] * count)
        bus.update(transactions=8, cacheLines=lines)
        native_system.write_tree(out, tiles)
        backend = generator.Backend(out, "hw")
        product = SimpleNamespace(backend=backend, assets=assets, lines=lines)
        native_system.platform(out, out, bus, product=product)
        stage = backend.stages["NativePlatform"]
        assert stage["backend"] == "hw" and stage["reference"] == "release" and "fallback" not in stage
        proof = (out / stage["proof"]).read_text()
        bits = 128 + 28 - (lines.bit_length() - 1)
        assert f'["lines_ext.mem", {lines * bits}]' in proof
        assert f'["present", {lines}]' in proof and "theorem trace" in proof
        assert (out / "bootrom.bin").read_bytes().endswith((out / "system.dtb").read_bytes())
        print(f"PASS {count}-hart NativePlatform ROM, cache and trace equivalence", flush=True)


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
        boundary = elaborate_tile(tile, 64, directory, root, UPSTREAM, False)
        if tile == "boom":
            platform64(root, boundary)
        design = Events(directory / "events.fcb")
        for name in leaves:
            path = root / f"{tile}-{name}"
            compare(path, name, independent(design, name))
            designs[path] = name
        if tile == "boom":
            # Force exactly the graph path used for the tile, including
            # signed arithmetic, inferred widths, and dynamic vector writes.
            for name in ("RocketALU", "RVCExpander", "BranchDecode", "CompareRecFN",
                         "MaxPeriodFibonacciLFSR", "BoomRAS"):
                path = root / f"boom-graph-{name}"
                compare(path, name, independent(design, name), backend="hw-graph",
                        sequential=name in {"MaxPeriodFibonacciLFSR", "BoomRAS"})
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
            for n in (2, 64):
                shutil.copyfile(Path(tmp) / f"platform{n}/HWEquiv_NativePlatform.lean",
                                args.proofs / f"NativePlatform{n}.lean")
            for path in designs:
                shutil.copyfile(path / "HWEquiv.lean", args.proofs / f"{path.name}.lean")
        if args.report:
            report = {"scope": "Standalone FCB1 to SV, six fresh processes per backend. "
                               "Excludes elaboration, linking and Lean. Synchronous reset where present.",
                      "host": platform.platform(),
                      "designs": {p.name: timings(p, top) for p, top in designs.items()}}
            args.report.write_text(json.dumps(report, indent=2) + "\n")
