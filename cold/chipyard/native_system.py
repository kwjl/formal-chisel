"""Integrated native Chisel systems. Never consumes Scala artifacts or generated RTL."""

import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import Future, ThreadPoolExecutor
from pathlib import Path
from queue import SimpleQueue
from threading import Event

import boom_reset
import cpu_adapters as cpu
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


class BoomReset:
    """Bind normal-branch proofs to the two ordered RTL inputs of the reset check."""

    SOURCE = boom_reset.ORIGINAL["hw"]
    LINKED = boom_reset.DIGESTS["hw"]

    def __init__(self):
        self.files = {}
        self.checked = False

    def apply(self, work, linked=None):
        if self.files is None or self.files:
            raise ValueError("duplicate deterministic BOOM reset input")
        self.files = boom_reset.read_split(work)
        if boom_reset.digest_split(self.files) != self.SOURCE:
            raise ValueError("unexpected normal BOOM reset source")
        if linked is None:
            boom_reset.apply_reset(work, self.files)
        else:
            # Link the checked split from memory. Rewriting the temporary
            # modules and opening them again copies the entire tile twice.
            files = boom_reset.transform_split(self.files)
            with linked.open("wb") as stream:
                stream.writelines(self._fragments(files))

    @staticmethod
    def _fragments(files):
        # Use the exact separators from lower_tile. Keep split modules
        # separate during translation and replay to avoid whole-tile copies.
        for i, data in enumerate(files.values()):
            if i:
                yield b"\n"
            yield data

    def write_normal(self, path):
        if not self.files:
            raise ValueError("missing private BOOM proof input")
        with path.open("wb") as stream:
            stream.writelines(self._fragments(self.files))

    def validate(self, linked):
        """Replay from the exact private proof input, independent of the export directory."""
        self.checked = False
        if not self.files or hashlib.sha256(linked).hexdigest() != self.LINKED:
            raise ValueError("unexpected linked BOOM reset tile")
        replay = boom_reset.transform_split(self.files)
        offset = 0
        for data in self._fragments(replay):
            if not linked.startswith(data, offset):
                raise ValueError("reset transformation differs from linked BOOM tile")
            offset += len(data)
        if offset != len(linked):
            raise ValueError("reset transformation differs from linked BOOM tile")
        self.checked = True

    def release_normal(self):
        """Retire the normal split after both of its consumers have finished."""
        if not self.checked:
            raise ValueError("unchecked BOOM reset transformation")
        self.files = None

    def audit(self):
        if not self.checked:
            raise ValueError("unchecked BOOM reset transformation")
        return self.expected()

    @classmethod
    def expected(cls):
        return {"mode": "deterministic", "source_sha256": cls.SOURCE,
                "linked_sha256": cls.LINKED, "private_tile_proofs": "normal-branch",
                "shared_reset": "queues-controls-and-cache-validity",
                "shared_proofs": "normal-branch", "reapplied": True}


def lower_tile(kind, work, out, profile, backend=None):
    events = work / "events.fcb"
    # Large BOOM's LSU and collapsing issue queues otherwise put thousands
    # of temporaries into one procedure. Bound the dataflow state per process
    # in the linked Slang import, with the same export for both frontends.
    flags = ["--separate-always"] if kind == "boom" and profile in ("fast", "auto", "hw", "hw-only", "hw-synth", "hw-icarus") else []
    if backend:
        backend.lower(kind, TILE_NAMES[kind], events, work, *flags)
        if kind == "boom" and backend.reset is not None:
            return backend.reset.apply(work, out / "BoomTile.sv")
    else:
        subprocess.run([TOOLS / "direct", events, profile, *flags], cwd=work, check=True)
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


def negotiate(out, tiles, limits, *, product=None):
    size = 0x40000 if tiles[0].startswith("sodor") else 0x10000000
    command = [TOOLS / "chisel", "--fabric", HERE / "Fabric.scala"]
    clients = list(map(str, limits))
    if product:
        size = product.memory
        mode = ["--fabric-mmio", str(product.peripheral["address"])] if product.peripheral else ["--fabric"]
        command = [*product.command, *mode, product.root / "Fabric.scala"]
        clients = [f"{i}:{limits[i]}" + (cpu.client(product.adapters[tiles[i]]) if tiles[i] in product.adapters else "")
                   for i in product.order]
    result = json.loads(subprocess.check_output([*command, str(size), *clients]))
    ports = result["edges"][:-1]
    if product:
        # Keep the resolved crossbar slot. Index the edges by global hart
        # identity so the linker can route any valid port permutation.
        ports.sort(key=lambda edge: int(edge["source"].removeprefix("tile")))
        result["edges"][:-1] = ports
    if (result["dataBits"] != 128 or len(ports) != len(tiles) or
            sorted(p["sinkPort"] for p in ports) != list(range(len(tiles)))):
        raise ValueError("Incompatible system fabric")
    result["tiles"] = tiles
    if product and product.adapters:
        result["adapters"] = product.adapters
    if product and product.peripheral:
        result["peripheral"] = product.peripheral
    for i, p in enumerate(ports):
        if p["source"] != "tile" + str(i) or p["endSourceId"] != limits[i]:
            raise ValueError("Unexpected source binding")
    (out / "fabric.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def platform(work, out, bus, *, product=None, scala_backend=None):
    def run(name, *args):
        directory = work / name
        directory.mkdir()
        events = directory / "events.fcb"
        if product:
            cmd = ["--run-module", events, product.assets / (name + ".ir")]
        else:
            cmd = ["--generate", events, name, HERE / (name + ".scala")]
        subprocess.run([TOOLS / "chisel", *cmd, *args], check=True)
        backend = product.backend if product else scala_backend
        if backend:
            backend.lower(name, name, events, directory)
        else:
            subprocess.run([TOOLS / "direct", events, "fast"], cwd=directory, check=True)
        return contents(directory)

    raw = (out / "bootrom.bin").read_bytes()
    # Compose little-endian 32-bit words into bus beats inside Chisel. Only
    # the data and negotiated parameters vary across generator invocations.
    words = work / "boot-words.bin"
    words.write_bytes(raw + bytes(-len(raw) % 16))
    params = [f"--sequence=bootWords={words}", f"cacheLines={product.lines if product else 1024}"]
    regions = bus["regions"].copy()
    if "peripheral" in bus:
        window = regions.pop()
        if window["base"] != bus["peripheral"]["address"] or window["mask"] != 4095:
            raise ValueError("Incorrect MMIO window")
        params.append(f"peripheralPage={window['base'] >> 12}")
    for name, region in zip(("ram", "rom", "clint", "plic"), regions, strict=True):
        off = region["mask"].bit_length()
        if region["mask"] != (1 << off) - 1 or region["base"] & region["mask"]:
            raise ValueError("Non-contiguous or unaligned address window")
        params.extend([f"{name}Lo={off}", f"{name}Prefix={region['base'] >> off}"])
    body = run("NativePlatform", *params)
    data = re.findall(r"128'h([a-fA-F0-9]+)", body.split("'{", 1)[1].split("};", 1)[0])
    actual = b"".join(int(x, 16).to_bytes(16, "little") for x in reversed(data))
    if actual[:len(raw)] != raw:
        raise ValueError("CIRCT boot ROM differs from the expected program and device tree")
    (out / "NativePlatform.sv").write_text(body)
    if "transactions" in bus:
        return ((product.assets if product else HERE) / "NativeMemory.sv").read_text()
    axi = run("NativeAXI")
    (out / "NativeAXI.sv").write_text(axi)
    return axi


def instance(module, name, ports):
    bindings = ",\n    ".join(f".{p}({net})" for p, net in ports.items())
    return f"  {module} {name} (\n    {bindings}\n  );\n"


def adapter_master(desc, i, edge, ports, concurrent):
    """Bind all five coherent channels directly, or insert the negotiated A/D bridge."""
    cpu.check_edge(desc, edge)
    slot = edge["sinkPort"]
    mode = cpu.protocol(desc)
    rtl, signals = "", {}
    clock = dict(clock="clock", reset="reset")
    pins = {**clock, "io_hartid": f"10'd{i}", "io_reset_vector": "32'h10000",
            **{f"io_{irq}": f"{irq}[{i}]" for irq in ("msip", "mtip", "meip", "seip")}}
    if mode != "tlc":
        inputs, outputs = cpu.interface(desc)
        for key, width in (inputs | outputs).items():
            if key.startswith("io_inv_"):
                pins[key] = f"{key[3:]}[{slot}]"
            elif key not in cpu.COMMON:
                net = f"{mode}_{i}_{key}"
                signals[key] = net
                rtl += f"  wire [{width - 1}:0] {net};\n"
        pins.update(signals)
    bridge = {**clock, **signals}
    if mode == "axi4wt":
        bridge.update(atomic=f"cpu_atomic[{slot}]", exclusive_ok=f"cpu_exokay[{slot}]")
    elif mode == "axi4" and concurrent:
        bridge.update(io_axi_awatop="6'b0", exclusive_ok="1'b0")
    for direction, _, pin in ports:
        net = f"{pin}[{slot}]"
        if mode == "tlc":
            width = cpu.source_bits(desc)
            if width < 4 and pin.endswith("_source"):
                if direction == "input":
                    rtl += f"  assign {net}[3:{width}] = '0;\n"
                net += f"[{width - 1}:0]"
            pins[pin.replace("auto_buffer_out_", "io_tl_")] = net
        elif pin.startswith(("auto_buffer_out_a_", "auto_buffer_out_d_")):
            bridge[pin] = net
        elif direction == "input":
            rtl += f"  assign {net} = '0;\n"
    rtl += instance(desc["top"], f"tile_{i}", {desc["pins"].get(p, p): net for p, net in pins.items()})
    if mode != "tlc":
        module = cpu.BRIDGES[mode]
        if mode in cpu.AXI:
            module += f' #(.ID_BITS({desc["idBits"]}), .DEPTH({desc["depth"]}))'
        if mode == "axi4wt":
            module = module[:-1] + ", .WT(1))"
        rtl += instance(module, f"bridge_{i}", bridge)
    return rtl


def manager_ports(out):
    manager_file = "NativeFabric.sv" if (out / "NativeFabric.sv").exists() else "NativeCoherence.sv"
    hdr = (out / manager_file).read_text().split(");", 1)[0]
    ports = re.findall(r"(input|output) wire \[N-1:0\](\[\d+:0\])? (auto_buffer_out_\w+)", hdr)
    if len(ports) < 40:
        raise ValueError("Incomplete TileLink manager")
    return ports


def coherent(out, bus, boundaries, assets=HERE):
    concurrent = "transactions" in bus
    name = "NativeFabric.sv" if concurrent else "NativeCoherence.sv"
    shutil.copyfile(assets / name, out / name)
    count = len(bus["tiles"])
    ports = manager_ports(out)
    rtl = "".join(f"  wire [{count - 1}:0]{width} {p};\n" for _, width, p in ports)
    adapters = bus.get("adapters", {})
    if concurrent:
        rtl += f"""  wire [{count-1}:0][5:0] cpu_atomic;
  wire [{count-1}:0] cpu_exokay, inv_valid, inv_ready;
  wire [{count-1}:0][31:0] inv_address;
  wire fabric_fault, memory_fault, platform_ready, pause, refill_valid;
  wire resp_valid, resp_error, mem_resp_valid, mem_resp_ready, mem_resp_error;
  wire [3:0] tag, resp_tag, mem_resp_tag;
  wire [31:0] refill_address;
  wire [127:0] resp_data, mem_resp_data;
  assign fault = fabric_fault || memory_fault;
  assign ready = platform_ready && !pause;
"""
    for file in cpu.bridges(adapters):
        shutil.copyfile(assets / file, out / file)
    unused = {}
    for kind in boundaries:
        tile = TILE_NAMES[kind]
        body = (out / (tile + ".sv")).read_text().split("module " + tile + "(", 1)[1].split(");", 1)[0]
        unused[kind] = re.findall(r"^  output +(?:\[\d+:0\] +)?(auto_(?!buffer_out_)\w+)", body, re.M)
    for i, kind in enumerate(bus["tiles"]):
        edge = bus["edges"][i]
        slot = edge["sinkPort"]
        if concurrent and edge.get("protocol") != "axi4wt":
            rtl += f"  assign cpu_atomic[{slot}] = 0;\n  assign inv_ready[{slot}] = 0;\n"
        if kind in adapters:
            rtl += adapter_master(adapters[kind], i, edge, ports, concurrent)
            continue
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


def manager_parameters(bus):
    """The wrapper and typed manager observations must use identical overrides."""
    # Probe the client's D-cache range. Its base is zero for Rocket,
    # BOOM and Shuttle. Vexii uses a separate range for uncached traffic.
    ports = bus["edges"][:-1]
    params = {"N": len(ports)}
    if any(e.get("protocol") == "tlc" for e in ports):
        # Nibbles are indexed by negotiated crossbar slot, not by hart ID.
        packed = sum(e.get("probeSource", 0) << (4 * e["sinkPort"]) for e in ports)
        params["PROBE_SOURCES"] = f"{4 * len(ports)}'h{packed:x}"
    else:
        bases = {edge.get("probeSource", 0) for edge in ports}
        if len(bases) != 1:
            raise ValueError("Inconsistent probe bases")
        base = bases.pop()
        if base:
            params["PROBE_SOURCE"] = f"4'd{base}"
    if "transactions" in bus:
        wt = sum(1 << e["sinkPort"] for e in ports if e.get("protocol") == "axi4wt")
        params.update(DEPTH=bus["transactions"], WT=f"{len(ports)}'h{wt:x}")
    return params


def manager(bus):
    name = "NativeFabric" if "transactions" in bus else "NativeCoherence"
    overrides = ", ".join(f".{key}({v})" for key, v in manager_parameters(bus).items())
    return f"  {name} #({overrides}) manager (.*);\n"


def wrapper(out, bus, boundaries, axi, assets=HERE):
    count = len(bus["tiles"])
    first = bus["tiles"][0]
    concurrent = "transactions" in bus
    master = {}
    pins = ["input wire clock, reset, external_irq", "output wire fault"]
    constants = []
    for side in ("ar", "aw"):
        for suffix, width, value in [("id", 4, 0), ("len", 8, 1), ("size", 3, 3), ("burst", 2, 1),
                                     ("lock", 1, 0), ("cache", 4, 0), ("prot", 3, 0), ("qos", 4, 0)]:
            name = f"mem_axi4_0_{side}_bits_{suffix}"
            bits = f"[{width - 1}:0] " if width > 1 else ""
            pins.append(f"output wire {bits}{name}")
            if concurrent and suffix == "id":
                master[f"io_{side}_bits_id"] = name
                continue
            constants.append(f"  assign {name} = {width}'d{value};")
    for direction, width, p in re.findall(r"^  (input|output) +(?:wire +)?(\[\d+:0\])? *(io_(?:ar|aw|w|r|b)_\w+)", axi, re.M):
        if p in master:
            continue
        net = "mem_axi4_0_" + p[3:]
        pins.append(f"{direction} wire {width} {net}")
        master[p] = net
    if len(master) != (23 if concurrent else 21):
        raise ValueError(f"Unexpected AXI interface: {list(master)}")
    rtl = "module NativeSystem(\n  " + ",\n  ".join(pins) + "\n);\n" + "\n".join(constants) + "\n"
    rtl += f"""  wire [{count-1}:0] msip, mtip, meip, seip;
  wire valid, ready, error, mem_valid, mem_ready, mem_error, device_valid, device_error;
  wire [31:0] address;
  wire [15:0] wmask;
  wire [127:0] wdata, rdata, mem_rdata, device_rdata;
"""
    if boundaries or bus.get("adapters"):
        rtl += coherent(out, bus, boundaries, assets)
    else:
        adapter = "NativeIbex" if first == "ibex" else "NativeCVA6"
        shutil.copyfile(HERE / f"{adapter}.sv", out / f"{adapter}.sv")
        rtl += f"  {adapter} tile_0 (.*);\n  assign fault = 1'b0;\n"
    sup = int(first != "ibex")
    contexts = f".SUPERVISOR({sup})"
    if bus.get("adapters"):
        mask = "".join("1" if t not in bus["adapters"] or bus["adapters"][t].get("supervisor") else "0"
                       for t in reversed(bus["tiles"]))
        contexts = f".SUPERVISOR_MASK({count}'b{mask})"
    valid, data, error = "device_valid", "device_rdata", "device_error"
    if "peripheral" in bus:
        module = bus["peripheral"]["top"]
        page = bus["peripheral"]["address"] >> 12
        valid, data, error = "device_valid && !selected", "onboard_data", "onboard_error"
        rtl += f"""  wire [127:0] onboard_data, auxiliary_data;
  wire onboard_error, auxiliary_error;
  wire selected = address[31:12] == 20'h{page:x};
  assign device_rdata = selected ? auxiliary_data : onboard_data;
  assign device_error = selected ? auxiliary_error : onboard_error;
  {module} peripheral (
    .clock(clock), .reset(reset), .io_valid(device_valid && selected),
    .io_address(address[11:0]), .io_wdata(wdata), .io_wmask(wmask),
    .io_rdata(auxiliary_data), .io_error(auxiliary_error)
  );
"""
    rtl += f"""  NativeDevices #(.N({count}), {contexts}) devices (
    .clock(clock), .reset(reset), .external_irq(external_irq),
    .msip(msip), .mtip(mtip), .meip(meip), .seip(seip),
    .valid({valid}), .address(address), .wdata(wdata), .wmask(wmask),
    .rdata({data}), .error({error})
  );
"""
    common = {"clock": "clock", "reset": "reset", "io_address": "address", "io_wmask": "wmask"}
    router = ["valid", "ready", "rdata", "error", "mem_valid", "mem_ready", "mem_rdata", "mem_error",
              "device_valid", "device_rdata", "device_error"]
    platform_pins = {**common, **{"io_" + p: p for p in router}}
    if concurrent:
        for filename in ("NativeMemory.sv", "NativeResponses.sv"):
            shutil.copyfile(assets / filename, out / filename)
        platform_pins.update(io_valid="valid && !pause", io_ready="platform_ready",
                             io_mem_error="1'b0", io_mem_rdata="mem_resp_data",
                             io_refill_valid="refill_valid", io_refill_address="refill_address")
        rtl += "  NativeResponses responses (.*);\n"
        rtl += instance(f"NativeMemory #(.DEPTH({bus['transactions']}))", "master",
                        {**common, "io_valid": "mem_valid", "io_ready": "mem_ready",
                         "io_wdata": "wdata", "io_tag": "tag", "fault": "memory_fault",
                         **{"io_resp_" + k: "mem_resp_" + k for k in ("valid", "ready", "tag", "error", "data")},
                         **master})
    else:
        if (assets / "NativeMemory.sv").exists():
            platform_pins.update(io_refill_valid="mem_valid && mem_ready && !mem_error && !(|wmask)",
                                 io_refill_address="address")
        rtl += instance("NativeAXI", "master", {**common, "io_valid": "mem_valid", "io_ready": "mem_ready",
                       "io_rdata": "mem_rdata", "io_wdata": "wdata", "io_error": "mem_error", **master})
    rtl += instance("NativePlatform", "platform", platform_pins)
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


def _tiles(core, count, product):
    if product:
        return product.tiles
    if core == "mixed":
        return ["rocket"] * (count - count // 2) + ["boom"] * (count // 2)
    return [core] * count


def build(out, core, count, sodor, *, upstream=UPSTREAM, scala_tile=False, product=None, scala_backend=None):
    if product and scala_tile:
        raise ValueError("Cannot mix a generator library with the JVM frontend")
    tiles = _tiles(core, count, product)
    assets = product.assets if product else HERE
    write_tree(out, tiles, product.memory if product else 0x10000000,
               product.peripheral if product else None, adapters=product.adapters if product else None)
    if core in sodor:
        import sodor_system
        return sodor_system.build(out, *sodor[core], bus=negotiate(out, tiles, [1]))
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=2) as pool:
        work = Path(tmp)
        files, boundaries = [], {}
        bus = None
        lowerings = []
        if product:
            files.extend(product.cpu_files)
            futures = {k: pool.submit(product.tile, k, work / k, out)
                       for k in dict.fromkeys(tiles) if k not in product.adapters}
            for kind, future in futures.items():
                boundaries[kind] = future.result()
                lowerings.append(pool.submit(lower_tile, kind, work / kind, out,
                                              product.backend.profile, product.backend))
                files.append(TILE_NAMES[kind] + ".sv")
            limits = [product.limits[k] if k in product.adapters else boundaries[k]["endSourceId"]
                      for k in tiles]
        elif core in TILES:
            # The fabric needs negotiated IDs, not the tile's SystemVerilog.
            # Both frontends use the same schedule and join before linking.
            boundary = elaborate_tile(core, count, work / core, out, upstream, scala_tile)
            lowerings.append(pool.submit(lower_tile, core, work / core, out,
                                         scala_backend.profile if scala_backend else "fast", scala_backend))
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
            files.extend(TILE_NAMES[k] + ".sv" for k in boundaries)
            limits = [boundaries[k]["endSourceId"] for k in tiles]
        if bus is None:
            bus = negotiate(out, tiles, limits, product=product)
        if (boundaries or (product and product.adapters)) and (assets / "NativeFabric.sv").exists():
            bus["transactions"] = product.transactions if product else 8
            bus["cacheLines"] = product.lines if product else 1024
            (out / "fabric.json").write_text(json.dumps(bus, indent=2) + "\n")
        axi = platform(work, out, bus, product=product, scala_backend=scala_backend)
        for lowering in lowerings:
            lowering.result()
        if len(boundaries) == 2:
            namespace_rocket(out)
        shutil.copyfile(assets / "NativeDevices.sv", out / "NativeDevices.sv")
        wrapper(out, bus, boundaries, axi, assets)
        files.extend(p.name for p in sorted(out.glob("Native*.sv")) if p.name != "NativeSystem.sv")
        (out / "filelist.f").write_text("\n".join(files + ["NativeSystem.sv"]) + "\n")
    return "NativeSystem"


def transaction_proof(out, bus):
    """Prove the negotiated capacity and tag bounds used by Wiring.lean."""
    depth = bus["transactions"]
    cde = out / "cde.json"
    if cde.exists() and json.loads(cde.read_text())["resolved"]["memoryTransactions"] != depth:
        raise ValueError("CDE and fabric transaction counts differ")
    # Wiring.tile_routes checks the instantiated memory depth, manager
    # depth, AXI ID widths, WT and probe parameters against this contract.
    slots = [(e["sinkPort"], int(e.get("protocol") == "axi4wt")) for e in bus["edges"][:-1]]
    wt = sum(enabled << slot for slot, enabled in slots)
    endpoint = bus["edges"][-1]
    end = endpoint["endSinkId"]
    # Uncached-only graphs can negotiate no GrantAck sinks. They still
    # need the full set of internal memory tags.
    coherent = str(any(e["hasBCE"] for e in bus["edges"][:-1])).lower()
    return (ROOT / "formal/Nonblocking.lean").read_text().removeprefix("import Std") + f"""
theorem transaction_capacity : {depth} ∈ ([4, 8, 16] : List Nat) ∧ {depth} ≤ 2^4 ∧
    ({coherent} = true → {depth} ≤ {end} ∧ {end} ≤ 2^{endpoint['sinkBits']}) := by decide
theorem distinct_tags (i j : Fin {depth}) (different : i ≠ j) :
    BitVec.ofNat 4 i.val ≠ BitVec.ofNat 4 j.val :=
  HartId.distinct (by decide) i j different
def snoopRoutes : List (Nat × Nat) := {slots}
theorem snoop_mask : snoopRoutes.length = {len(bus["tiles"])} ∧
    snoopRoutes.all (fun (slot, wt) => decide ({wt} / 2^slot % 2 = wt)) = true := by decide
"""


def _slot_uniqueness(slots, ids):
    # Deciding Nodup compares every pair of slots. For a straight-through
    # crossbar, Lean can reuse the checked identity wiring and range lemma.
    # The definitional equality checks the literal slot list independently.
    if slots == ids:
        return """by
  rw [show slots = routed from rfl, wiring]
  exact List.nodup_range"""
    return "by decide"


def certificate(out, tiles, memory=0x10000000, cache_lines=1024, order=None, adapters=None):
    """Bind the proof to the emitted hart wiring, FDT and resolved bus."""
    sv = (out / "NativeSystem.sv").read_text()
    bus = json.loads((out / "fabric.json").read_text())
    count = len(tiles)
    adapters = adapters or {}
    if bus["tiles"] != tiles or len(bus["edges"]) != count + 1 or bus.get("adapters", {}) != adapters:
        raise ValueError("Fabric topology changed")
    concurrent = "transactions" in bus
    if concurrent:
        # These are explicit *specification* IDs. The independent pin-map
        # theorem checks actual instance inputs in the same verify() call.
        ids, routes = [], []
        for i, edge in enumerate(bus["edges"][:-1]):
            if edge["source"] != f"tile{i}":
                raise ValueError("Unexpected processor endpoint")
            ids.append(i)
            if tiles[i] in adapters:
                cpu.check_edge(adapters[tiles[i]], edge)
                routes.append((i, edge["sinkPort"]))
    elif adapters or tiles[0] in TILE_NAMES:
        # The v1 archive has a separate, blocking NativeCoherence wrapper.
        matches = re.findall(r"^  (\w+) tile_(\d+) \((.*?)\n  \);", sv, re.M | re.S)
        if len(matches) != count:
            raise ValueError("Unexpected processor count")
        ids = []
        if adapters:
            wiring = manager_ports(out)
            bridges = {idx: (module, body) for module, idx, body in re.findall(
                r"^  (Native(?:Word|AXI4)TL[^\n]*?) bridge_(\d+) \((.*?)\n  \);", sv, re.M | re.S)}
            routes = []
        for i, (kind, index, ports) in enumerate(matches):
            edge = bus["edges"][i]
            if int(index) != i or edge["source"] != f"tile{i}":
                raise ValueError("Unexpected processor instance")
            if tiles[i] in adapters:
                desc = adapters[tiles[i]]
                cpu.check_edge(desc, edge)
                hart, slot = cpu.route(desc, ports, bridges.get(index), wiring, sv)
                if kind != desc["top"] or slot != edge["sinkPort"] or hart != i:
                    raise ValueError(f"Incorrect CPU adapter wiring on hart {i}")
                ids.append(hart)
                routes.append((hart, slot))
                continue
            if kind != TILE_NAMES[tiles[i]] or ".auto_reset_vector_in(32'h10000)" not in ports:
                raise ValueError("Unexpected tile or reset vector")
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
    peripheral = bus.get("peripheral")
    if peripheral:
        base = peripheral["address"]
        if ((not concurrent and (f"wire selected = address[31:12] == 20'h{base >> 12:x};" not in sv or
                                 f"  {peripheral['top']} peripheral (" not in sv)) or
                (bus["regions"][-1]["base"], bus["regions"][-1]["mask"]) != (base, 4095)):
            raise ValueError("Peripheral routing mismatch")
    dts, dtb = serialize(tree(tiles, memory, peripheral, adapters=adapters))
    if (ids != list(range(count)) or (out / "system.dts").read_text() != dts or
            (out / "system.dtb").read_bytes() != dtb or not (out / "bootrom.bin").read_bytes().endswith(dtb)):
        raise ValueError("Native hart ID or device tree mismatch")
    geometry = ""
    if adapters or tiles[0] in TILES:
        ram = bus["regions"][0]
        if (ram["base"], ram["mask"] + 1) != (0x80000000, memory):
            raise ValueError("Memory map disagrees with the device tree")
        slots = [e["sinkPort"] for e in bus["edges"][:-1]]
        if order is not None and [slots[i] for i in order] != list(range(count)):
            raise ValueError("Negotiated port order differs from the specification")
        rtl = (out / "NativePlatform.sv").read_text()
        (shape,) = re.findall(r"^module lines_(\d+)x(\d+)\(", rtl, re.M)
        depth, entry = map(int, shape)
        # 128 bits of data, the rest of the row is tag storage. Four
        # address bits select a byte in the 16-byte sector.
        index = cache_lines.bit_length() - 1
        geometry = f"""
def slots : List Nat := {slots}
theorem slots_unique : slots.Nodup := {_slot_uniqueness(slots, ids)}
theorem slots_bound : slots.all (fun i => decide (i < {count})) = true := by decide
theorem cache_geometry : {depth} = 2^{index} ∧ {index} + ({entry} - 128) + 4 = 32 ∧
    16 * {depth} = {16 * cache_lines} := by decide
"""
    ranges = sorted((e["sourceOffset"], e["endSourceId"]) for e in bus["edges"][:-1])
    width = bus["sourceBits"]
    regions = sorted((r["base"], r["mask"] + 1) for r in bus["regions"])
    proof = ""
    if adapters:
        from native_tree import adapter_proof
        legacy = None if concurrent else sv
        proof = adapter_proof(tiles, adapters, (out / "bootrom.bin").read_bytes(), legacy)
        proof += cpu.proof(out, adapters, routes, [bus["edges"][i] for i, _ in routes], legacy)
        if "CVA6" in adapters:
            import cva6
            proof += cva6.adapter_proof(out / adapters["CVA6"]["file"], memory, cpu.protocol(adapters["CVA6"]) == "axi4wt" or count == 1)
    elif tiles[0] == "vexii":
        from vexii_native import probe_proof
        proof = probe_proof(bus)
    if "transactions" in bus:
        proof += transaction_proof(out, bus)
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
{geometry}{proof}end NativeSystem
"""


FABRIC_PROOFS = {"Atomic.lean", "Directory.lean", "Fabric.lean", "Memory.lean", "MemoryRTL.lean",
                 "Monitor.lean", "Transaction.lean", "Slot.lean", "Composition.lean",
                 "Ports.lean", "Ingress.lean", "Selection.lean", "Transfer.lean", "Progress.lean", "Routing.lean",
                 "AXILive.lean", "Network.lean", "Live.lean", "GrantOrder.lean"}
CACHE_PROOFS = {"Cache.lean", "CacheLink.lean", "CacheLive.lean", "Wiring.lean", "Isolation.lean", "Coherence.lean"}

BOOM_PROOFS = {"RVFI.lean", "BoomALU.lean", "Permission.lean", "Probe.lean", "ProbeBase.lean", "ProbeUnit.lean",
               "Grants.lean", "Replay.lean", "Data.lean", "Eviction.lean",
               "Writeback.lean", "Private.lean", "Buffers.lean", "BufferGraph.lean", "Xbar.lean",
               "HazardBits.lean", "Hazard.lean", "Flights.lean", "Transit.lean", "ProbeClock.lean", "Global.lean",
               "Refill.lean", "Visibility.lean", "TagBits.lean", "Tag.lean", "TagLoad.lean",
               "Snoop.lean", "Collector.lean", "Match.lean", "Load.lean", "LoadMiss.lean", "Reply.lean",
               "LoadLSU.lean", "Latest.lean", "CoreLoad.lean", "LoadGrant.lean", "ReplyA.lean", "ReplyManager.lean",
               "ReplyBits.lean", "ReplyOrder.lean", "ReplyRoute.lean"}


def cache_proofs(tiles):
    return (CACHE_PROOFS | (BOOM_PROOFS if "boom" in tiles else set()) |
            ({"RocketALU.lean"} if "rocket" in tiles else set()))


def _fabric_inputs(folder, tiles, depth, adapters):
    # The independent transition proofs depend only on these primitives and
    # the CDE topology. Include the AXI bridge only if instantiated.
    names = ["NativeFabric.sv", "NativeMemory.sv", "NativeResponses.sv"]
    if "NativeAXI4TL.sv" in cpu.bridges(adapters):
        names.append("NativeAXI4TL.sv")
    return {name: (folder / name).read_bytes() for name in names} | {
        "fabric.json": json.dumps({"tiles": tiles, "transactions": depth, "adapters": adapters}, sort_keys=True).encode()
    }


def _linked_fabric(out):
    bus = json.loads((out / "fabric.json").read_text())
    if "transactions" not in bus:
        if (out / "NativeFabric.sv").exists():
            raise ValueError("Missing transaction depth for NativeFabric")
        return None
    inputs = _fabric_inputs(out, bus["tiles"], bus["transactions"], bus.get("adapters", {}))
    linked = (out / "filelist.f").read_text().splitlines()
    if (any(linked.count(name) != 1 for name in inputs if name.endswith(".sv")) or
            ("NativeAXI4TL.sv" in linked) != ("NativeAXI4TL.sv" in inputs)):
        raise ValueError("Fabric proof inputs must be linked exactly once")
    return inputs


def _cache_inputs(out):
    fabric = (out / "fabric.json").read_bytes()
    names = ["NativePlatform.sv", "NativeSystem.sv", "NativeDevices.sv"]
    contract = json.loads(fabric)
    tiles = contract["tiles"]
    if "NativeWordTL.sv" in cpu.bridges(contract.get("adapters", {})):
        names.append("NativeWordTL.sv")
    names.extend(dict.fromkeys(name + ".sv" for core, name in TILE_NAMES.items() if core in tiles))
    linked = (out / "filelist.f").read_text().splitlines()
    if any(linked.count(name) != 1 for name in names):
        raise ValueError("Cache proof inputs must be linked exactly once")
    return {"fabric.json": fabric} | {name: (out / name).read_bytes() for name in names}


def lean_workers():
    """Bound concurrent Lean modules independently of host CPU detection."""
    value = os.getenv("FC_LEAN_JOBS", "9")
    if not re.fullmatch("[1-9]", value):
        raise ValueError("FC_LEAN_JOBS must be an integer from 1 through 9")
    return min(int(value), os.cpu_count() or 1)


def _proof_definitions(name, code):
    """Skip executable IR for the generated system proofs' logical models."""
    # These closed templates use kernel reduction and BV certificates. Lean
    # still elaborates each definition, exports its body and checks each
    # theorem. In particular, Decidable instances may use the logical model.
    # Keep this local to generated proofs. The reset replay and SRAM byte
    # checks outside this DAG have their own execution and proof settings.
    code = re.sub(r"^(private )?(def|abbrev|instance) ", r"\1noncomputable \2 ", code, flags=re.M)
    # Avoid deriving unused constructor injectivity lemmas. Three modules
    # use their own mk.injEq explicitly and Load's bv_decide requires them
    # during structure normalization. Imported Prod/List lemmas are unchanged.
    if name not in {"Directory.lean", "Refill.lean", "LoadMiss.lean", "Load.lean"}:
        code = re.sub(r"\A(?:import [\w.]+\n)+", r"\g<0>set_option genInjectivity false\n", code)
    return code


def _prove_fabric(inputs, lean, platform=None, translated=None, *, linked=None, shared_only=False,
                  reset=None):
    from build import lean as sdk_lean, module_mode, product_checker, release_module_scratch
    from fabric_proof import cache_certificates, certificates

    # Keep the Lean workers bounded. Extraction runs independently so a
    # newly finished import can unlock its successors even during a large
    # tile import. Only this thread mutates the dependency graph.
    workers = lean_workers()
    logical = reset is not None and module_mode()
    with (tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=workers) as pool,
          ThreadPoolExecutor(max_workers=1) as translator):
        folder = Path(tmp)
        # Compile the export driver from source in this invocation. Count it
        # against the same worker budget. Early proofs use the stock CLI
        # while it builds, so checking never waits on this optimization.
        checker = pool.submit(product_checker, folder) if logical and lean is sdk_lean else None
        for name, data in inputs.items():
            (folder / name).write_bytes(data)
        proofs = certificates(folder)
        required = FABRIC_PROOFS | ({"Bridge.lean"} if "NativeAXI4TL.sv" in inputs else set())
        if proofs.keys() != required:
            raise ValueError("Missing fabric proof obligations")
        todo, done, jobs = set(proofs), set(), {}
        events = SimpleQueue()
        if checker is not None:
            jobs[checker] = None
            checker.add_done_callback(events.put)
        cache_job = None
        imports = {}

        def dependencies(name):
            if name not in imports:
                imports[name] = {dep + ".lean" for dep in re.findall(r"^import (\w+)", proofs[name], re.MULTILINE)
                                 if dep != "Std"}
            return imports[name]

        required_objects = None
        expected = CACHE_PROOFS if shared_only else cache_proofs(json.loads(inputs["fabric.json"])["tiles"])
        if platform is not None:
            platform.add_done_callback(events.put)

        # Prefer ready modules with the most work on their longest remaining
        # import path, estimated from 64-hart proof times. For instance,
        # Monitor unlocks Composition, GrantOrder, Collector and Match.
        # Actual Lean imports below determine readiness for every design.
        order = """Memory Ports Slot Directory Ingress Fabric AXILive Transaction
                   Progress Atomic Data Permission Selection Routing Transfer
                   Network Replay ProbeBase Monitor HazardBits Composition Refill
                   ProbeUnit Buffers GrantOrder Cache Snoop Private RVFI Load
                   Transit CacheLink Writeback ReplyBits Grants ReplyRoute Collector
                   Probe Hazard Flights LoadMiss ReplyA CacheLive ReplyManager TagBits
                   Isolation LoadLSU ReplyOrder Live Wiring ProbeClock Match
                   Coherence Reply Eviction TagLoad MemoryRTL BufferGraph Visibility
                   Latest Tag BoomALU Global Xbar CoreLoad LoadGrant""".split()
        priority = {name + ".lean": i for i, name in enumerate(order)}
        overlap = linked is not None and BOOM_PROOFS <= expected

        if overlap:
            # Wake the scheduler immediately when the linker's high-water
            # phase ends. Never require this event to finish the proof DAG.
            linked.add_done_callback(events.put)

        def extracted(name, code):
            events.put((name, code))

        while todo or jobs or platform is not None or cache_job is not None:
            # The full BOOM import reaches about 1.2 GB, and each concurrent
            # Lean process can add another 250 MB. Limit simultaneous workers
            # during elaboration, translation and import. Never block on the
            # linker. Even a single worker can finish the whole proof graph.
            limit = max(1, workers - 1) if cache_job is not None else workers
            if overlap and not linked.done():
                # Reset modules skip executable IR. Fit eight of these
                # workers alongside lowering, then reserve a slot for the
                # platform checker during extraction. During linked import,
                # the large Network dependency chain used to wait as seven
                # workers drained to four. Admit up to six while Network is
                # still queued, then fall back to four for the import peak.
                # This is only an admission heuristic. Never wait for any
                # particular module or exceed the overall job limit.
                if platform is not None and logical:
                    limit = min(limit, 8)
                elif platform is not None or cache_job is not None:
                    limit = min(limit, 7 if logical else 6)
                elif logical and "Network.lean" in todo:
                    limit = min(limit, 6)
                else:
                    limit = min(limit, 4)
            for name in sorted(todo, key=lambda k: (priority.get(k, len(order)), k)):
                if len(jobs) >= limit:
                    break
                if dependencies(name) <= done:
                    # Keep every possible import until the final projection
                    # arrives. After that, leaves only need kernel checking.
                    if required_objects is None and platform is None and cache_job is None:
                        required_objects = set().union(*(dependencies(k) for k in proofs))
                    export = required_objects is None or name in required_objects
                    code = _proof_definitions(name, proofs[name]) if logical else proofs[name]
                    job = pool.submit(lean, folder, name, code, module=True, export=export)
                    jobs[job] = name
                    job.add_done_callback(events.put)
                    todo.remove(name)
            if not jobs and platform is None and cache_job is None:
                raise ValueError(f"Unresolved Lean imports in {sorted(todo)}")
            event = events.get()
            if event is linked:
                continue
            if isinstance(event, tuple):
                key, code = event
                if key not in expected or key in proofs:
                    raise ValueError(f"Unexpected or duplicate Lean module {key}")
                proofs[key] = code
                todo.add(key)
            elif event is platform:
                for key, data in platform.result().items():
                    (folder / key).write_bytes(data)
                platform = None
                options = {}
                if reset is not None:
                    private = folder / "normal"
                    private.mkdir()
                    reset.write_normal(private / "BoomTile.sv")
                    options["private_tile"] = private
                cache_job = translator.submit(cache_certificates, folder, extracted=extracted,
                                              shared_only=shared_only, **options)
                cache_job.add_done_callback(events.put)
            elif event is cache_job:
                cache = cache_job.result()
                if reset is not None:
                    with (private / "BoomTile.sv").open("rb") as source:
                        if hashlib.file_digest(source, "sha256").hexdigest() != reset.SOURCE:
                            raise ValueError("private BOOM tile changed during extraction")
                if cache.keys() != expected:
                    raise ValueError("Missing cache proof obligations")
                if any(cache[k] != proofs[k] for k in cache.keys() & proofs.keys()):
                    raise ValueError("Changed cache proof during extraction")
                todo.update(cache.keys() - proofs.keys())
                proofs.update(cache)
                cache_job = None
                if translated is not None:
                    translated.set()
            elif event is checker:
                lean = checker.result()
                jobs.pop(checker)
            else:
                event.result()
                name = jobs.pop(event)
                # Only release successful exports. No consumer may begin
                # importing this module until its scratch parts are gone.
                release_module_scratch(folder, name)
                done.add(name)
        return {name: (folder / name).read_bytes() for name in proofs}


class _PendingProofs:
    def __init__(self, pool, inputs, lean, *, shared_only=False, reset=None):
        self.inputs = inputs
        self.reset = reset
        self.cache = Future()
        self.translated = Event()
        self.linked = Future()
        self.checked = pool.submit(_prove_fabric, inputs, lean, self.cache, self.translated,
                                   linked=self.linked, shared_only=shared_only, reset=reset)
        # Release the verifier even on a failure before translation starts.
        self.checked.add_done_callback(lambda _: self.translated.set())


def verified_build(out, core, count, sodor, lean, *, upstream=UPSTREAM, scala_tile=False, product=None, scala_backend=None):
    """Check fabric RTL concurrently with both native and reference elaboration."""
    if scala_backend and (not scala_tile or product):
        raise ValueError("Scala benchmark backend needs a Scala tile")
    backend = product.backend if product else scala_backend
    reset = backend.reset if backend else None
    if reset is not None and (backend.profile != "hw-only" or core != "boom" or count != 64
                              or (product and (product.peripheral or product.adapters))):
        raise ValueError("deterministic reset requires hw-only and 64 homogeneous Large BOOM harts")
    shared_only = backend is not None and backend.profile == "hw-synth"
    if shared_only and (core != "boom" or (product and (product.peripheral or product.adapters))):
        raise ValueError("hw-synth requires a homogeneous Large BOOM system")
    assets = product.assets if product else HERE
    with ThreadPoolExecutor(max_workers=1) as pool:
        pending = None
        if (product or core in TILE_NAMES or core == "mixed") and (assets / "NativeFabric.sv").is_file():
            inputs = _fabric_inputs(assets, _tiles(core, count, product), product.transactions if product else 8,
                                    product.adapters if product else {})
            pending = _PendingProofs(pool, inputs, lean, shared_only=shared_only, reset=reset)
        if reset is not None and pending is None:
            raise ValueError("deterministic reset requires the nonblocking native fabric")
        if shared_only and pending is None:
            raise ValueError("hw-synth requires the nonblocking native fabric")
        try:
            top = build(out, core, count, sodor, upstream=upstream, scala_tile=scala_tile,
                        product=product, scala_backend=scala_backend)
            if pending:
                pending.cache.set_result(_cache_inputs(out))
                if reset is not None:
                    import soc_reset
                    soc_reset.install(out, pending.inputs, pending.cache.result())
        except BaseException as error:
            if pending and not pending.cache.done():
                pending.cache.set_exception(error)
            raise
        verify(out, core, count, lean, product=product, _pending=pending)
    return top


def verify(out, core, count, lean, *, product=None, _pending=None):
    tiles = _tiles(core, count, product)
    proof = (certificate(out, tiles, product.memory, product.lines, product.order, product.adapters)
             if product else certificate(out, tiles))
    if product and product.peripheral:
        proof += product.proof.removeprefix("import Std")
    with ThreadPoolExecutor(max_workers=2) as pool:
        # A separate verify() call always checks fresh RTL, even when the
        # directory already contains proof files from an earlier publication.
        if _pending is None:
            inputs = _linked_fabric(out)
            if inputs is not None:
                cache_inputs = _cache_inputs(out)
                _pending = _PendingProofs(pool, inputs, lean)
                _pending.cache.set_result(cache_inputs)
        job = pool.submit(lean, out, "Platform.lean", proof)
        replay = None
        if _pending is not None and _pending.reset is not None:
            replay = pool.submit(_pending.reset.validate, _pending.cache.result()["BoomTile.sv"])
        # Adapter certificates already import the complete linked design
        # to read the actual Moore module types before checking Lean.
        import_linked = not product or not product.adapters
        try:
            if _pending is not None and (import_linked or replay is not None):
                # Import the full system while Lean checks the translated
                # views. The large tile importers have released their IR.
                _pending.translated.wait()
            if replay is not None:
                # The private proof snapshot has been checked. Finish the
                # independent reset replay, then release the normal RTL
                # before the linked import reaches its memory peak. The
                # linked snapshot remains live through the final comparison.
                replay.result()
                _pending.reset.release_normal()
            if import_linked:
                check_rtl(out, "NativeSystem")
        finally:
            if _pending is not None:
                _pending.linked.set_result(None)
        job.result()
        if _pending is not None:
            proofs = _pending.checked.result()
            fabric, cache = _pending.inputs, _pending.cache.result()
            if _pending.reset is not None:
                import soc_reset
                fabric, cache = soc_reset.render(fabric), soc_reset.render(cache)
            if _linked_fabric(out) != fabric or _cache_inputs(out) != cache:
                raise ValueError("Linked fabric differs from the Lean proof inputs")
            for name, data in proofs.items():
                (out / name).write_bytes(data)
    if core.startswith("sodor"):
        import sodor
        lean(out, "TrapAddress.lean", sodor.proof(out))
    elif core == "ibex":
        import ibex
        lean(out, "BootAddress.lean", ibex.proof(out))
    elif core == "cva6":
        import cva6
        lean(out, "MemoryMap.lean", cva6.proof(out))


def check_rtl(out, top):
    checker = TOOLS / "check-sv"
    if checker.is_file() and not os.getenv("CIRCT_VERILOG"):
        inputs = (out / "filelist.f").read_text().splitlines()
        subprocess.run([checker, top, *inputs], cwd=out, check=True)
    else:
        subprocess.run([circt_verilog(), "--import-only", "--single-unit", "-DSYNTHESIS",
                        f"--top={top}", "@filelist.f", "-o", os.devnull], cwd=out, check=True)
