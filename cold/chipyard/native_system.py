"""Integrated native Chisel systems. Never consumes Scala artifacts or generated RTL."""

import json
import os
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from native_tree import write_tree
from sources import ROOT, circt_verilog

HERE = Path(__file__).resolve().parent
TOOLS = ROOT / ".tools/cold"
UPSTREAM = ROOT / ".tools/upstream"
TILES = {
    "rocket": (ROOT / "examples/RocketBoundary.scala", "WithNBigCores"),
    "boom": (ROOT / "cold/src/main/scala/Elaborate.scala", "WithNLargeBooms"),
}

# The JVM references share top-level names across the two BOOM and
# Shuttle revisions. A homogeneous system needs exactly one definition.
TILE_NAMES = {"rocket": "RocketTile", "boom": "BoomTile", "boom3": "BoomTile",
              "shuttle": "ShuttleTile", "shuttle3": "ShuttleTile", "vexii": "VexiiTile"}


def contents(work):
    return "\n".join((work / f).read_text() for f in (work / "filelist.f").read_text().splitlines())


def generate(work, name, scala):
    work.mkdir()
    design, events = work / (name + ".scala"), work / (name + ".fcb")
    design.write_text(scala)
    subprocess.run([TOOLS / "chisel", "--generate", events, name, design], check=True)
    subprocess.run([TOOLS / "direct", events, "fast"], cwd=work, check=True)
    return contents(work)


def compile_tile(kind, count, work, out, upstream, scala_tile, *, profile="fast"):
    if kind not in TILES:
        if scala_tile:
            raise ValueError("Only the Large BOOM v4 reference can be substituted")
        if kind == "boom3":
            import boom3
            return boom3.build(kind, work, out, profile, count=count, upstream=upstream)
        if kind in ("shuttle", "shuttle3"):
            import shuttle
            return shuttle.build(kind, work, out, profile)
        raise ValueError(f"Unexpected tile {kind}")
    boundary = elaborate_tile(kind, count, work, out, upstream, scala_tile)
    lower_tile(kind, work, out, profile)
    return boundary


def elaborate_tile(kind, count, work, out, upstream, scala_tile):
    """Resolve the tile boundary before the independent CIRCT lowering."""
    work.mkdir()
    entry, mixin = TILES[kind]
    design = work / "Design.scala"
    body = entry.read_text().replace(f"{mixin}(64)", f"{mixin}({count})")
    body = body.replace("tiles.size == 64", f"tiles.size == {count}").replace("0 until 64", f"0 until {count}")
    design.write_text(body)
    events = work / "events.fcb"
    report = out / f"{kind}.json"
    if scala_tile:
        if kind != "boom" or count != 64:
            raise ValueError("The matched Scala tile benchmark requires 64 Large BOOM harts")
        # Benchmark only. The reference and native tile use identical CIRCT
        # and platform logic. Inspect the native boundary for linking widths.
        info = subprocess.check_output([TOOLS / "chisel", "--inspect", upstream, design])
        report.write_text(json.dumps({"design": json.loads(info), "frontend": "scala"}))
        subprocess.run([(TOOLS / "java").read_text().strip(), "-Xmx10g", "-cp",
                        (TOOLS / "classpath").read_text().strip(), "cold.Elaborate",
                        events, "--direct"], cwd=work, check=True)
    else:
        subprocess.run([TOOLS / "chisel", "--system-tile", upstream, design,
                        ROOT / "cold/meta/large.json", report, events, str(count)], check=True)
    return json.loads(report.read_text())["design"]["boundary"]


def lower_tile(kind, work, out, profile):
    args = [TOOLS / "direct", work / "events.fcb", profile]
    # Large BOOM's LSU and collapsing issue queues otherwise put thousands
    # of temporaries into one procedure. Bound the dataflow state per process
    # in the linked Slang import, with the same export for both frontends.
    if kind == "boom" and profile == "fast":
        args.append("--separate-always")
    subprocess.run(args, cwd=work, check=True)
    with (out / f"{TILE_NAMES[kind]}.sv").open("wb") as rtl:
        for i, name in enumerate((work / "filelist.f").read_text().splitlines()):
            if i:
                rtl.write(b"\n")
            with (work / name).open("rb") as src:
                shutil.copyfileobj(src, rtl)


def namespace_rocket(out):
    # Rocket and BOOM have independent specializations with colliding
    # internal module names. Rename only declarations and instance types.
    p = out / "RocketTile.sv"
    rtl = p.read_text()
    names = set(re.findall(r"^module (\w+)", rtl, re.M)) - {"RocketTile"}

    def prefix(m):
        return m[1] + ("Rocket_" if m[2] in names else "") + m[2]

    rtl = re.sub(r"^(module |  )(\w+)(?=[ (])", prefix, rtl, flags=re.M)
    p.write_text(rtl)


def negotiate(out, tiles, limits):
    size = 0x40000 if tiles[0].startswith("sodor") else 0x10000000
    result = json.loads(subprocess.check_output(
        [TOOLS / "chisel", "--fabric", HERE / "Fabric.scala", str(size), *map(str, limits)]))
    ports = result["edges"][:-1]
    if (result["dataBits"] != 128 or len(ports) != len(tiles) or
            sorted(p["sinkPort"] for p in ports) != list(range(len(tiles)))):
        raise ValueError("Incompatible system fabric")
    result["tiles"] = tiles
    for i, p in enumerate(ports):
        if p["source"] != "tile" + str(i) or p["endSourceId"] != limits[i]:
            raise ValueError("Unexpected source binding")
    (out / "fabric.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def platform(work, out, bus):
    raw = (out / "bootrom.bin").read_bytes()
    # Form each beat from four 32-bit literals (the host parser takes i64).
    words = []
    for pos in range(0, len(raw), 16):
        lanes = [int.from_bytes(raw[i:i + 4], "little") for i in range(pos, pos + 16, 4)]
        words.append("Cat(" + ", ".join(f"{v}.U(32.W)" for v in reversed(lanes)) + ")")

    def select(region):
        off = region["mask"].bit_length()
        return f"(a(31,{off}) === {region['base'] >> off}.U)"

    memory, rom, *devices = bus["regions"]
    scala = (HERE / "NativePlatform.scala").read_text()
    scala = scala.replace("InMemory", select(memory)).replace("InBootROM", select(rom))
    scala = scala.replace("InDevices", " || ".join(map(select, devices))).replace("BootWords", ",\n".join(words))
    body = generate(work / "platform", "NativePlatform", scala)
    data = re.findall(r"128'h([a-fA-F0-9]+)", body.split("'{", 1)[1].split("};", 1)[0])
    actual = b"".join(int(x, 16).to_bytes(16, "little") for x in reversed(data))
    if actual[:len(raw)] != raw:
        raise ValueError("CIRCT boot ROM differs from the expected program and device tree")
    (out / "NativePlatform.sv").write_text(body)
    axi = generate(work / "axi", "NativeAXI", (HERE / "NativeAXI.scala").read_text())
    (out / "NativeAXI.sv").write_text(axi)
    return axi


def instance(module, name, ports):
    bindings = ",\n    ".join(f".{p}({net})" for p, net in ports.items())
    return f"  {module} {name} (\n    {bindings}\n  );\n"


def coherent(out, bus, boundaries):
    name = "NativeCoherence.sv"
    shutil.copyfile(HERE / name, out / name)
    count = len(bus["tiles"])
    hdr = (out / name).read_text().split(");", 1)[0]
    ports = re.findall(r"(input|output) wire \[N-1:0\](\[\d+:0\])? (auto_buffer_out_\w+)", hdr)
    if len(ports) < 40:
        raise ValueError("Incomplete TileLink manager")
    rtl = "".join(f"  wire [{count - 1}:0]{width} {p};\n" for _, width, p in ports)
    unused = {}
    for kind in boundaries:
        tile = TILE_NAMES[kind]
        body = (out / (tile + ".sv")).read_text().split("module " + tile + "(", 1)[1].split(");", 1)[0]
        unused[kind] = re.findall(r"^  output +(?:\[\d+:0\] +)?(auto_(?!buffer_out_)\w+)", body, re.M)
    for i, kind in enumerate(bus["tiles"]):
        edge = bus["edges"][i]
        slot = edge["sinkPort"]
        tile = TILE_NAMES[kind]
        width = boundaries[kind]["sourceBits"]
        if width != edge["sourceBits"] or not edge["hasBCE"]:
            raise ValueError(f"Invalid coherent endpoint for {tile}")
        pins = {"clock": "clock", "reset": "reset", "auto_hartid_in": f"10'd{i}",
                "auto_reset_vector_in": "32'h10000", "auto_int_local_in_0_0": "1'b0",
                "auto_int_local_in_1_0": f"msip[{i}]", "auto_int_local_in_1_1": f"mtip[{i}]",
                "auto_int_local_in_2_0": f"meip[{i}]", "auto_int_local_in_3_0": f"seip[{i}]"}
        for direction, _, p in ports:
            net = f"{p}[{slot}]"
            if width < 4 and p.endswith("_source"):
                if direction == "input":
                    rtl += f"  assign {net}[3:{width}] = '0;\n"
                net += f"[{width - 1}:0]"
            pins[p] = net
        pins.update({p: "" for p in unused[kind]})
        rtl += instance(tile, f"tile_{i}", pins)
    return rtl + manager(bus)


def manager(bus):
    # Probe the client's D-cache range. Its base is zero for Rocket,
    # BOOM and Shuttle. Vexii uses a separate range for uncached traffic.
    bases = {edge.get("probeSource", 0) for edge in bus["edges"][:-1]}
    if len(bases) != 1:
        raise ValueError("The coherence manager requires a common probe base")
    base = bases.pop()
    extra = f", .PROBE_SOURCE(4'd{base})" if base else ""
    return f"  NativeCoherence #(.N({len(bus['tiles'])}){extra}) manager (.*);\n"


def wrapper(out, bus, boundaries, axi):
    count = len(bus["tiles"])
    first = bus["tiles"][0]
    master = {}
    pins = ["input wire clock, reset, external_irq", "output wire fault"]
    constants = []
    for side in ("ar", "aw"):
        for suffix, width, value in [("id", 4, 0), ("len", 8, 1), ("size", 3, 3), ("burst", 2, 1),
                                     ("lock", 1, 0), ("cache", 4, 0), ("prot", 3, 0), ("qos", 4, 0)]:
            name = f"mem_axi4_0_{side}_bits_{suffix}"
            bits = f"[{width - 1}:0] " if width > 1 else ""
            pins.append(f"output wire {bits}{name}")
            constants.append(f"  assign {name} = {width}'d{value};")
    for direction, width, p in re.findall(r"^  (input|output) +(\[\d+:0\])? *(io_(?:ar|aw|w|r|b)_\w+)", axi, re.M):
        net = "mem_axi4_0_" + p[3:]
        pins.append(f"{direction} wire {width} {net}")
        master[p] = net
    if len(master) != 21:
        raise ValueError(f"Unexpected AXI interface: {list(master)}")
    rtl = "module NativeSystem(\n  " + ",\n  ".join(pins) + "\n);\n" + "\n".join(constants) + "\n"
    rtl += f"""  wire [{count-1}:0] msip, mtip, meip, seip;
  wire valid, ready, error, mem_valid, mem_ready, mem_error, device_valid, device_error;
  wire [31:0] address;
  wire [15:0] wmask;
  wire [127:0] wdata, rdata, mem_rdata, device_rdata;
"""
    if boundaries:
        rtl += coherent(out, bus, boundaries)
    else:
        adapter = "NativeIbex" if first == "ibex" else "NativeCVA6"
        shutil.copyfile(HERE / f"{adapter}.sv", out / f"{adapter}.sv")
        rtl += f"  {adapter} tile_0 (.*);\n  assign fault = 1'b0;\n"
    sup = int(first != "ibex")
    rtl += f"""  NativeDevices #(.N({count}), .SUPERVISOR({sup})) devices (
    .clock(clock), .reset(reset), .external_irq(external_irq),
    .msip(msip), .mtip(mtip), .meip(meip), .seip(seip),
    .valid(device_valid), .address(address), .wdata(wdata), .wmask(wmask),
    .rdata(device_rdata), .error(device_error)
  );
"""
    common = {"clock": "clock", "reset": "reset", "io_address": "address", "io_wmask": "wmask"}
    router = ["valid", "ready", "rdata", "error", "mem_valid", "mem_ready", "mem_rdata", "mem_error",
              "device_valid", "device_rdata", "device_error"]
    rtl += instance("NativePlatform", "platform", {**common, **{"io_" + p: p for p in router}})
    rtl += instance("NativeAXI", "master", {**common, "io_valid": "mem_valid", "io_ready": "mem_ready",
                   "io_rdata": "mem_rdata", "io_wdata": "wdata", "io_error": "mem_error", **master})
    (out / "NativeSystem.sv").write_text(rtl + "endmodule\n")


def compile_vexii(work, out, tiles, *, profile="fast"):
    import vexii_native
    client = vexii_native.client()
    bus = negotiate(out, tiles, [client["endSourceId"]] * len(tiles))
    for edge in bus["edges"][:-1]:
        edge["probeSource"] = client["probeSource"]
    boundary = vexii_native.build(work, out, client, bus, profile=profile)
    (out / "fabric.json").write_text(json.dumps(bus, indent=2) + "\n")
    return boundary, bus


def standalone(out, core, lean):
    """Expose a single coherent client and certify its source-ID capacity."""
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        probe = ""
        if core == "vexii":
            from vexii_native import probe_proof
            boundary, bus = compile_vexii(work, out, [core])
            probe = probe_proof(bus)
        else:
            boundary = compile_tile(core, 1, work / core, out, UPSTREAM, False)
            bus = negotiate(out, [core], [boundary["endSourceId"]])
    top = TILE_NAMES[core]
    rtl = (out / (top + ".sv")).read_text().split("module " + top + "(", 1)[1].split(");", 1)[0]
    width = boundary["sourceBits"]
    for channel in "abcd":
        pin = f"auto_buffer_out_{channel}_bits_source"
        if not re.search(rf"\[{width-1}:0\] +{pin}\b", rtl):
            raise ValueError(f"Unexpected TileLink source field {pin}")
    if bus["sourceBits"] != width or not bus["hasBCE"]:
        raise ValueError("Incompatible client and external bus")
    code = (ROOT / "formal/Platform.lean").read_text() + f"""
theorem tile_sources : Platform.Separate {width} [(0, {boundary["endSourceId"]})] :=
  Platform.checked (by decide)
{probe}"""
    (out / "filelist.f").write_text(top + ".sv\n")
    lean(out, "TileLink.lean", code)
    return top


def build(out, core, count, sodor, *, upstream=UPSTREAM, scala_tile=False):
    if core == "mixed":
        tiles = ["rocket"] * (count - count // 2) + ["boom"] * (count // 2)
    else:
        tiles = [core] * count
    write_tree(out, tiles)
    if core in sodor:
        import sodor_system
        return sodor_system.build(out, *sodor[core], bus=negotiate(out, tiles, [1]))
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=2) as pool:
        work = Path(tmp)
        files, boundaries = [], {}
        bus = None
        lowering = None
        if core in TILES:
            # The fabric needs negotiated IDs, not the tile's SystemVerilog.
            # Both frontends use the same schedule and join before linking.
            boundary = elaborate_tile(core, count, work / core, out, upstream, scala_tile)
            lowering = pool.submit(lower_tile, core, work / core, out, "fast")
            boundaries[core] = boundary
            limits = [boundary["endSourceId"]] * count
            files.append(TILE_NAMES[core] + ".sv")
        elif core == "vexii":
            boundaries[core], bus = compile_vexii(work, out, tiles)
            files.append(TILE_NAMES[core] + ".sv")
        elif core in ("ibex", "cva6"):
            if core == "ibex":
                import ibex as box
            else:
                import cva6 as box
            files.append(box.build(out) + ".sv")
            limits = [1]
        else:
            futures = {k: pool.submit(compile_tile, k, tiles.count(k), work / k, out, upstream, scala_tile)
                       for k in dict.fromkeys(tiles)}
            boundaries = {k: job.result() for k, job in futures.items()}
            if len(boundaries) == 2:
                namespace_rocket(out)
            files.extend(TILE_NAMES[k] + ".sv" for k in boundaries)
            limits = [boundaries[k]["endSourceId"] for k in tiles]
        if bus is None:
            bus = negotiate(out, tiles, limits)
        axi = platform(work, out, bus)
        if lowering:
            lowering.result()
        shutil.copyfile(HERE / "NativeDevices.sv", out / "NativeDevices.sv")
        wrapper(out, bus, boundaries, axi)
        files.extend(p.name for p in sorted(out.glob("Native*.sv")) if p.name != "NativeSystem.sv")
        (out / "filelist.f").write_text("\n".join(files + ["NativeSystem.sv"]) + "\n")
    return "NativeSystem"


def certificate(out, tiles):
    """Bind the proof to the emitted hart wiring, FDT and resolved bus."""
    sv = (out / "NativeSystem.sv").read_text()
    bus = json.loads((out / "fabric.json").read_text())
    count = len(tiles)
    if bus["tiles"] != tiles or len(bus["edges"]) != count + 1:
        raise ValueError("Fabric topology changed")
    if tiles[0] in TILE_NAMES:
        matches = re.findall(r"^  (\w+)Tile tile_(\d+) \((.*?)\n  \);", sv, re.M | re.S)
        ids = []
        for i, (kind, index, ports) in enumerate(matches):
            if int(index) != i or kind + "Tile" != TILE_NAMES[tiles[i]]:
                raise ValueError("Unexpected processor instance")
            hart, = re.findall(r"\.auto_hartid_in\(10'd(\d+)\)", ports)
            slot = bus["edges"][i]["sinkPort"]
            for channel in "abcde":
                signal = f"auto_buffer_out_{channel}_valid"
                if f".{signal}({signal}[{slot}])" not in ports:
                    raise ValueError(f"Wrong TileLink port on {index}")
            ids.append(int(hart))
        if manager(bus) not in sv:
            raise ValueError("Missing coherence manager")
    elif tiles[0].startswith("sodor"):
        ids = list(map(int, re.findall(r"\.io_hartid\(32'd(\d+)\)", sv)))
        if not re.search(r"\.io_hartid\s*\(io_hartid\)", (out / "SodorSystem.sv").read_text()):
            raise ValueError("Disconnected Sodor hart ID")
    else:
        name = "NativeIbex" if tiles[0] == "ibex" else "NativeCVA6"
        if f"{name} tile_0" not in sv:
            raise ValueError("Missing CPU adapter")
        ids = list(map(int, re.findall(r"\.hart_id_i\((?:32|64)'d(\d+)\)", (out / f"{name}.sv").read_text())))
    from native_tree import platform as tree, serialize
    dts, dtb = serialize(tree(tiles))
    if (ids != list(range(count)) or (out / "system.dts").read_text() != dts or
            (out / "system.dtb").read_bytes() != dtb or not (out / "bootrom.bin").read_bytes().endswith(dtb)):
        raise ValueError("Native hart ID or device tree mismatch")
    ranges = sorted((e["sourceOffset"], e["endSourceId"]) for e in bus["edges"][:-1])
    width = bus["sourceBits"]
    regions = sorted((r["base"], r["mask"] + 1) for r in bus["regions"])
    proof = ""
    if tiles[0] == "vexii":
        from vexii_native import probe_proof
        proof = probe_proof(bus)
    return (ROOT / "formal/HartId.lean").read_text() + (ROOT / "formal/Platform.lean").read_text().removeprefix("import Std") + f"""
namespace NativeSystem
def routed : List Nat := {ids}
theorem wiring : routed = List.range {count} := by decide
theorem unique (i j : Fin {count}) (h : i ≠ j) :
    BitVec.ofNat 10 (routed[i.val]?.getD 0) ≠ BitVec.ofNat 10 (routed[j.val]?.getD 0) := by
  rw [wiring]
  simpa [List.getElem?_range, i.isLt, j.isLt] using
    HartId.distinct (w := 10) (by decide) i j h

def sources : List (Nat × Nat) := {ranges}
def addresses : List (Nat × Nat) := {regions}
theorem sources_separate : Platform.Separate {width} sources :=
  Platform.checked (by decide)
theorem addresses_separate : Platform.Separate 32 addresses :=
  Platform.checked (by decide)
{proof}end NativeSystem
"""


def verify(out, core, count, lean):
    tiles = [core] * count
    if core == "mixed":
        tiles = ["rocket"] * (count - count // 2) + ["boom"] * (count // 2)
    proof = certificate(out, tiles)
    with ThreadPoolExecutor(max_workers=1) as pool:
        job = pool.submit(lean, out, "Platform.lean", proof)
        checker = TOOLS / "check-sv"
        if checker.is_file() and not os.getenv("CIRCT_VERILOG"):
            inputs = (out / "filelist.f").read_text().splitlines()
            subprocess.run([checker, "NativeSystem", *inputs], cwd=out, check=True)
        else:
            subprocess.run([circt_verilog(), "--import-only", "--single-unit", "-DSYNTHESIS",
                            "--top=NativeSystem", "@filelist.f", "-o", os.devnull], cwd=out, check=True)
        job.result()
    if core.startswith("sodor"):
        import sodor
        lean(out, "TrapAddress.lean", sodor.proof(out))
    elif core == "ibex":
        import ibex
        lean(out, "BootAddress.lean", ibex.proof(out))
    elif core == "cva6":
        import cva6
        lean(out, "MemoryMap.lean", cva6.proof(out))
