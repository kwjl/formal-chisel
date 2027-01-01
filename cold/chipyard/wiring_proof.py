"""Check wrapper structure and translate the emitted NativeSystem wiring via CIRCT."""

import json
import re

import cpu_adapters as cpu

from fabric_proof import FORMAL, manager_wiring


def require(test, what):
    if not test:
        raise ValueError("Unsupported RTL wiring: " + what)


def single(sv, pattern):
    matches = re.findall(pattern, sv, re.MULTILINE)
    require(len(matches) == 1, pattern)
    return matches[0]


def module_header(path, name):
    """Read the ANSI header without decoding and stripping an entire flat tile."""
    pattern = rf"^module\s+{name}\b[^;]+;"
    raw = path.read_bytes()
    if raw.isascii() and b"\r" not in raw and not raw.startswith(b"module"):
        # Inspect every declaration, including duplicates. Unusual module
        # declarations and comments within the selected header still go
        # through the general scan below.
        standard = re.compile(rb"module (\w+)(?:\(|;| #\()")
        decls = [standard.match(raw, m.start() + 1) for m in re.finditer(rb"\nmodule\b", raw)]
        if all(decls):
            target = name.encode()
            matches = [m.start() for m in decls if m[1] == target]
            require(len(matches) == 1, pattern)
            start = matches[0]
            end = raw.find(b";", start)
            if end >= 0 and raw.find(b"//", start, end) < 0:
                require(raw.find(b"\nmodule ", start, end) < 0, pattern)
                return single(raw[start:end + 1].decode(), pattern)
    text = raw.decode().replace("\r\n", "\n").replace("\r", "\n")
    header = single(re.sub(r"//[^\n]*", "", text), pattern)
    require(not re.search(r"\nmodule\b", header), pattern)
    return header


# Specification only. Never infer channel fields or their directions from
# the RTL under test. All names resolve to typed HW operands or results.
TL = {
    "a": dict(opcode=3, param=3, size=4, source=4, address=32, mask=16, data=128, corrupt=1),
    "b": dict(opcode=3, param=2, size=4, source=4, address=32, mask=16, data=128, corrupt=1),
    "c": dict(opcode=3, param=3, size=4, source=4, address=32, data=128, corrupt=1),
    "d": dict(opcode=3, param=2, size=4, source=4, sink=4, denied=1, data=128, corrupt=1),
    "e": dict(sink=4),
}
AXI = {
    "ar": dict(addr=32, id=4), "aw": dict(addr=32, id=4),
    "w": dict(data=64, strb=8, last=1), "b": dict(id=4, resp=2),
    "r": dict(id=4, data=64, resp=2, last=1),
}


def fields(schema):
    for channel, payload in schema.items():
        yield channel, "valid", 1
        yield channel, "ready", 1
        for key, bits in payload.items():
            yield channel, "bits_" + key, bits


def links(bus):
    from native_system import TILE_NAMES

    tiles, edges = bus["tiles"], bus["edges"][:-1]
    n = len(tiles)
    require(len(edges) == n and sorted(e["sinkPort"] for e in edges) == list(range(n)), "edges")
    units = {"manager": "NativeFabric", "master": "NativeMemory",
             "platform": "NativePlatform", "responses": "NativeResponses",
             "devices": "NativeDevices"}
    pins = [
        ("devices.external_irq", "external_irq", 1),
        ("devices.address", "manager.address", 32),
        ("devices.wmask", "manager.wmask", 16),
        ("devices.wdata", "manager.wdata", 128),
        ("witness.clients", f"#{n}", 32),
        ("witness.depth", f"#{bus['transactions']}", 32),
        ("witness.entries", f"#{bus['transactions']}", 32),
    ]
    if "peripheral" in bus:
        units["peripheral"] = bus["peripheral"]["top"]
        pins += [("peripheral.io_address", "manager.address/32/0", 12),
                 ("peripheral.io_wmask", "manager.wmask", 16),
                 ("peripheral.io_wdata", "manager.wdata", 128)]
    else:
        pins.append(("devices.valid", "platform.io_device_valid", 1))
    for ch, key, width in fields(AXI):
        top, mem = f"mem_axi4_0_{ch}_{key}", f"master.io_{ch}_{key}"
        sends = (ch in ("ar", "aw", "w")) != (key == "ready")
        pins.append((top, mem, width) if sends else (mem, top, width))
    for ch in ("aw", "ar"):
        for key, width, value in (("len", 8, 1), ("size", 3, 3), ("burst", 2, 1),
                                  ("lock", 1, 0), ("cache", 4, 0), ("prot", 3, 0), ("qos", 4, 0)):
            pins.append((f"mem_axi4_0_{ch}_bits_{key}", f"#{value}", width))
    for i, (kind, e) in enumerate(zip(tiles, edges)):
        slot = e["sinkPort"]
        require(e["source"] == f"tile{i}", "edge")
        wt = int(e.get("protocol") == "axi4wt")
        base = e.get("probeSource", 0)
        pins += [(f"witness.mask/{n}/{slot}", f"#{wt}", 1),
                 (f"witness.sources/{4*n}/{4*slot}", f"#{base}", 4)]
        if not wt:
            pins += [(f"manager.cpu_atomic/{6*n}/{6*slot}", "#0", 6),
                     (f"manager.inv_ready/{n}/{slot}", "#0", 1)]
        inst = f"tile_{i}"
        desc = bus.get("adapters", {}).get(kind)
        sup = int(not desc or bool(desc.get("supervisor")))
        pins.append((f"witness.supervisors/{n}/{i}", f"#{sup}", 1))
        if desc:
            cpu.check_edge(desc, e)
            mode = cpu.protocol(desc)
            units[inst] = desc["top"]

            def physical(key):
                return inst + "." + desc["pins"].get(key, key)

            pins += [(physical("clock"), "clock", 1), (physical("reset"), "reset", 1),
                     (physical("io_hartid"), f"#{i}", 10),
                     (physical("io_reset_vector"), "#65536", 32)]
            for irq in ("msip", "mtip", "meip", "seip"):
                pins.append((physical("io_" + irq), f"devices.{irq}/{n}/{i}", 1))
            if mode != "tlc":
                bridge = f"bridge_{i}"
                units[bridge] = cpu.BRIDGES[mode]
                inputs, outputs = cpu.interface(desc)
                for key, width in (inputs | outputs).items():
                    if key in cpu.COMMON:
                        continue
                    a = physical(key)
                    b = (f"manager.{key[3:]}/{width*n}/{width*slot}"
                         if key.startswith("io_inv_") else bridge + "." + key)
                    pins.append((a, b, width) if key in inputs else (b, a, width))
                if mode in cpu.AXI:
                    for key, value in (("ID_BITS", desc["idBits"]), ("DEPTH", desc["depth"]), ("WT", wt)):
                        pins.append((f"witness.{bridge}_{key}", f"#{value}", 32))
                    if wt:
                        pins += [(f"manager.cpu_atomic/{6*n}/{6*slot}", bridge + ".atomic", 6),
                                 (bridge + ".exclusive_ok", f"manager.cpu_exokay/{n}/{slot}", 1)]
                    else:
                        pins += [(bridge + ".io_axi_awatop", "#0", 6),
                                 (bridge + ".exclusive_ok", "#0", 1)]
        else:
            mode = "tlc"
            require(not wt and (not base or kind == "vexii") and e["hasBCE"], "probe range")
            units[inst] = TILE_NAMES[kind]
            pins += [(inst + ".auto_hartid_in", f"#{i}", 10),
                     (inst + ".auto_reset_vector_in", "#65536", 32),
                     (inst + ".auto_int_local_in_0_0", "#0", 1)]
            for irq, pin in zip(("msip", "mtip", "meip", "seip"), ("1_0", "1_1", "2_0", "3_0")):
                pins.append((inst + ".auto_int_local_in_" + pin, f"devices.{irq}/{n}/{i}", 1))
        for ch, key, width in fields(TL):
            field = f"auto_buffer_out_{ch}_{key}"
            lane = f"manager.{field}/{n*width}/"
            port = lane + str(slot*width)
            sends = (ch in "ace") != (key == "ready")
            if mode != "tlc":
                if ch not in "ad":
                    if sends:
                        for low in range(0, width, 32):
                            pins.append((lane + str(slot*width+low), "#0", min(32, width-low)))
                    continue
                tile, bits = f"{bridge}.{field}", width
            else:
                tile = physical(f"io_tl_{ch}_{key}") if desc else f"{inst}.{field}"
                bits = e["sourceBits"] if key == "bits_source" else width
            require(0 < bits <= width, field)
            pins.append((port, tile, bits) if sends else (tile, port, bits))
            if sends and bits < width:
                pins.append((lane + str(slot*width + bits), "#0", width - bits))
    for inst in units:
        if inst.startswith("tile_") and tiles[int(inst[5:])] in bus.get("adapters", {}):
            continue
        for key in ("clock", "reset"):
            pins.append((inst + "." + key, key, 1))
    units["witness"] = "RoutingParams"
    return "tile_routes", units, pins


def certificate(out):
    from native_system import manager_parameters

    sv = (out / "NativeSystem.sv").read_text()
    bus = json.loads((out / "fabric.json").read_text())
    template = (FORMAL / "Wiring.lean.in").read_text()
    fabric = manager_wiring((out / "NativeFabric.sv").read_text(), manager_parameters(bus))
    page = bus.get("peripheral", {}).get("address", 0) >> 12
    device = (FORMAL / "DeviceWiring.lean.in").read_text() if "peripheral" in bus else ""
    return (template.replace("@nets@", netlist(out, sv, bus) + fabric)
            .replace("@device@", device.replace("@page@", str(page))))


def netlist(out, sv, bus):
    from comb_proof import extract
    from native_system import TILE_NAMES

    # Bind adapter declarations from the canonical ABI. NativeSystem.verify
    # separately checks every named pin against the linked Moore design.
    n = len(bus["tiles"])
    adapters = bus.get("adapters", {})
    require(sv.count("endmodule") == 1, "expected one wrapper")
    extra, taps = "", ""
    for i, kind in enumerate(bus["tiles"]):
        if kind in adapters and cpu.protocol(adapters[kind]) in cpu.AXI:
            for key in ("ID_BITS", "DEPTH", "WT"):
                extra += f", input [31:0] bridge_{i}_{key}"
                taps += f", bridge_{i}.{key}"
    sv = sv.replace("endmodule", f"""
  RoutingParams witness(manager.N, manager.DEPTH, master.DEPTH,
                         manager.PROBE_SOURCES, manager.WT, devices.SUPERVISOR_MASK{taps});
endmodule
""") + f"""
module RoutingParams(input [31:0] clients, depth, entries,
  input [{4*n-1}:0] sources, input [{n-1}:0] mask, supervisors{extra});
endmodule
"""
    for desc in adapters.values():
        fields = []
        for direction, ports in zip(("input", "output"), cpu.interface(desc)):
            fields.extend(f"{direction} [{w-1}:0] {desc['pins'].get(k, k)}" for k, w in ports.items())
        sv += f"module {desc['top']}(" + ", ".join(fields) + ");\nendmodule\n"
    names = ["NativeMemory", "NativeFabric", "NativeResponses", "NativePlatform", "NativeDevices"]
    names.extend(TILE_NAMES[k] for k in bus["tiles"] if k not in adapters)
    names.extend(sorted(f[:-3] for f in cpu.bridges(adapters)))
    for name in dict.fromkeys(names):
        sv += "\n" + module_header(out / (name + ".sv"), name) + "\nendmodule\n"
    device = {"devices.rdata": 128, "devices.error": 1}
    if "peripheral" in bus:
        # The MMIO response may be selected by a wrapper mux. Keep the
        # mux in place and preserve the post-mux external cut by name.
        name = bus["peripheral"]["top"]
        require(re.fullmatch(r"[A-Za-z_]\w*", name), "peripheral name")
        sv += f"""
module {name}(input clock, reset, io_valid, input [11:0] io_address,
  input [127:0] io_wdata, input [15:0] io_wmask,
  output [127:0] io_rdata, output io_error);
endmodule
"""
        device = {"device_rdata": 128, "device_error": 1}

    def pins(inst, **widths):
        return {inst + "." + key: width for key, width in widths.items()}

    command = pins("manager", valid=1, address=32, wmask=16, tag=4)
    response = pins(
        "master", io_resp_valid=1, io_resp_tag=4, io_resp_data=128, io_resp_error=1
    )
    b = {"reset": 1} | command | response
    bo = pins(
        "responses",
        reset=1,
        valid=1,
        address=32,
        wmask=16,
        tag=4,
        mem_resp_valid=1,
        mem_resp_tag=4,
        mem_resp_data=128,
        mem_resp_error=1,
    )
    c = (
        {"reset": 1}
        | pins("manager", valid=1, address=32, wmask=16, wdata=128)
        | pins("responses", pause=1, refill_valid=1, refill_address=32)
        | pins("master", io_ready=1, io_resp_data=128)
        | device
    )
    co = pins(
        "platform",
        reset=1,
        io_valid=1,
        io_address=32,
        io_wmask=16,
        io_refill_valid=1,
        io_refill_address=32,
        io_mem_ready=1,
        io_mem_rdata=128,
        io_mem_error=1,
        io_device_rdata=128,
        io_device_error=1,
    ) | pins("master", io_wdata=128)
    f = pins("platform", io_ready=1, io_mem_valid=1, io_error=1, io_rdata=128) | pins(
        "responses", pause=1
    )
    fo = pins("responses", ready=1, mem_valid=1, error=1, rdata=128) | pins(
        "manager", ready=1
    )
    m = (
        {"reset": 1}
        | pins("platform", io_mem_valid=1)
        | pins("manager", address=32, wmask=16, wdata=128, tag=4)
        | pins("responses", mem_resp_ready=1)
    )
    mo = pins(
        "master",
        reset=1,
        io_valid=1,
        io_address=32,
        io_wmask=16,
        io_wdata=128,
        io_tag=4,
        io_resp_ready=1,
    )
    reply = {"resp_valid": 1, "resp_tag": 4, "resp_data": 128, "resp_error": 1}
    views = [
        ("responseHW", b, bo),
        ("cacheHW", c, co),
        ("feedbackHW", f, fo),
        ("masterHW", m, mo),
        ("replyHW", pins("responses", **reply), pins("manager", **reply)),
        ("faultHW", {"manager.fabric_fault": 1, "master.fault": 1}, {"fault": 1}),
    ]
    if "peripheral" in bus:
        views.append(("deviceHW", {
            "platform.io_device_valid": 1, "manager.address": 32,
            "devices.rdata": 128, "devices.error": 1,
            "peripheral.io_rdata": 128, "peripheral.io_error": 1,
        }, {
            "devices.valid": 1, "peripheral.io_valid": 1,
            "platform.io_device_rdata": 128, "platform.io_device_error": 1,
        }))
    name, inputs, outputs = views[0]
    return extract(
        sv, "NativeSystem", inputs, outputs, name, slice=True, views=views[1:], links=links(bus)
    )
