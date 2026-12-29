"""Check wrapper structure and translate the emitted NativeSystem wiring via CIRCT."""

import json
import re
from collections import Counter

from fabric_proof import FORMAL


def require(test, what):
    if not test:
        raise ValueError("Unsupported RTL wiring: " + what)


def named(sv, instance):
    bodies = re.findall(r"\b" + instance + r"\s*\((.*?)\)\s*;", sv, re.DOTALL)
    require(len(bodies) == 1, instance)
    return parse(bodies[0], instance)


def parse(body, instance):
    result = {}
    for pin in body.split(","):
        m = re.fullmatch(r"\s*\.(\w+)\s*\(([^()]*)\)\s*", pin)
        require(m and m[1] not in result, instance + " pin " + pin[:64])
        result[m[1]] = re.sub(r"\s+", "", m[2])
    return result


def single(sv, pattern):
    matches = re.findall(pattern, sv, re.MULTILINE)
    require(len(matches) == 1, pattern)
    return matches[0]


def routes(out, sv, bus, manager):
    # Intern equivalent net vectors across harts. A vector contains the
    # index of each connected manager port in tile declaration order.
    tiles = bus["tiles"]
    if "boom" not in tiles:
        return ""
    n = len(tiles)
    tile = (
        (out / "BoomTile.sv")
        .read_text()
        .split("module BoomTile(", 1)[1]
        .split(");", 1)[0]
    )
    fabric = (out / "NativeFabric.sv").read_text().split(");", 1)[0]
    ends = re.findall(r"(input|output)\s+(\[\d+:0\])?\s*(auto_buffer_out_\w+)", tile)
    ports = re.findall(
        r"(input|output) wire \[N-1:0\](\[\d+:0\])? (auto_buffer_out_\w+)", fabric
    )
    names = [p for _, _, p in ports]
    require(len(names) == len(set(names)) == len(ends) == 42, "TileLink channel count")
    lines = Counter(sv.splitlines())
    for side, width, pin in ends:
        require(("input" if side == "output" else "output", width, pin) in ports, pin)
        require(lines[f"  wire [{n - 1}:0]{width} {pin};"] == 1, pin)
    require(
        len(re.findall(r"\bBoomTile\b", sv)) == tiles.count("boom"), "BOOM instances"
    )
    tile_pins = {}
    for i, body in re.findall(r"\bBoomTile tile_(\d+)\s*\(([^;]+)\);", sv):
        require(int(i) not in tile_pins, "duplicate tile " + i)
        tile_pins[int(i)] = parse(body, "BoomTile tile_" + i)
    vectors = {}
    actual, expected = [], []
    for i, kind in enumerate(tiles):
        if kind != "boom":
            continue
        edge = bus["edges"][i]
        slot = edge["sinkPort"]
        require(
            type(slot) is int and 0 <= slot < n and edge["source"] == f"tile{i}", "edge"
        )
        require(
            (manager["wt"] >> slot & 1) == (manager["sources"] >> (slot * 4) & 15) == 0,
            "BOOM probe range",
        )
        require(lines[f"  assign cpu_atomic[{slot}] = 0;"] == 1, "atomic")
        require(i in tile_pins, "missing BOOM tile")
        pins = tile_pins[i]
        require(
            pins["auto_hartid_in"] == f"10'd{i}"
            and pins["clock"] == "clock"
            and pins["reset"] == "reset",
            "BOOM identity",
        )
        require({p for p in pins if p in names} == set(names), "missing TileLink pins")
        order, indices = [], set()
        for _, _, pin in ends:
            net = re.fullmatch(r"(\w+)\[(\d+)\]", pins[pin])
            require(net and net[1] in names, pin)
            order.append(names.index(net[1]))
            indices.add(int(net[2]))
        require(len(indices) == 1, "split TileLink edge")
        code = vectors.setdefault(tuple(order), len(vectors))
        actual.append(f"({i},{indices.pop()},routing{code})")
        expected.append(f"({i},{slot},identityPins)")
    code = [f"def routing{id_} : List Nat := {list(p)}" for p, id_ in vectors.items()]
    code += [
        f"def identityPins : List Nat := {list(range(len(names)))}",
        "def linked : List (Nat × Nat × List Nat) := [" + ", ".join(actual) + "]",
        "theorem tile_routes : linked = [" + ", ".join(expected) + "] := rfl",
    ]
    return "\n".join(code)


def certificate(out):
    sv = re.sub(r"//[^\n]*", "", (out / "NativeSystem.sv").read_text())
    bus = json.loads((out / "fabric.json").read_text())
    n, depth = len(bus["tiles"]), bus["transactions"]
    manager = single(sv, r"^  NativeFabric #\((.*)\) manager \(\.\*\);$")
    pat = (
        rf"\.N\({n}\)(?:, \.PROBE_SOURCE\(4'd(\d+)\)|, \.PROBE_SOURCES\({4 * n}'h([\da-f]+)\))?"
        rf", \.DEPTH\({depth}\), \.WT\({n}'h([\da-f]+)\)"
    )
    param = re.fullmatch(pat, manager)
    require(param, "fabric parameters")
    sources = (
        int(param[2], 16) if param[2] else int(param[1] or 0) * ((16**n - 1) // 15)
    )
    single(sv, r"^  NativeResponses responses \(\.\*\);$")
    require(
        all(
            len(re.findall(rf"\b{m}\b", sv)) == 1
            for m in (
                "NativePlatform",
                "NativeResponses",
                "NativeMemory",
                "NativeFabric",
            )
        ),
        "instances",
    )
    master = named(sv, rf"NativeMemory #\(\.DEPTH\({depth}\)\) master")
    platform = named(sv, "NativePlatform platform")
    single(sv, r"^  assign ready = ([^;]+);$")
    # Only permit the one logic gate and one assignment driving the
    # response path. Inputs such as device data are external cut points.
    driven = re.findall(r"\bassign\s+(\w+)", sv)
    for net in [
        "clock",
        "reset",
        "address",
        "wdata",
        "wmask",
        "tag",
        "valid",
        "rdata",
        "error",
        "mem_ready",
        "mem_valid",
        "resp_valid",
        "resp_tag",
        "resp_error",
        "resp_data",
        "pause",
        "refill_valid",
        "refill_address",
        "mem_resp_data",
        "mem_resp_error",
        "mem_resp_tag",
        "mem_resp_ready",
        "mem_resp_valid",
        "platform_ready",
    ]:
        require(net not in driven, net + " multiply driven")
    require(driven.count("ready") == 1, "ready")
    axi = re.findall(
        r"\b(io_(?:ar|aw|w|r|b)_\w+)\b",
        (out / "NativeMemory.sv").read_text().split(");", 1)[0],
    )
    require(
        len(axi) == 23 and all(master[p] == "mem_axi4_0_" + p[3:] for p in axi),
        "AXI ports",
    )
    for pins in (master, platform):
        require(pins["clock"] == "clock" and pins["reset"] == "reset", "clock/reset")
    template = (FORMAL / "Wiring.lean.in").read_text()
    paths = routes(out, sv, bus, {"sources": sources, "wt": int(param[3], 16)})
    return template.replace("@nets@", netlist(out, sv, bus)).replace("@routes@", paths)


def netlist(out, sv, bus):
    from comb_proof import extract
    from native_system import TILE_NAMES, adapter_master, manager_ports

    # The leaf transitions are checked separately. Bind the actual
    # declarations so Slang resolves all wildcard ports and parameters.
    # Exclude only external adapter groups that match the negotiated
    # pin map byte for byte. They terminate on the tile side of manager,
    # outside all five views. A changed binding fails before removal.

    names = [
        "NativeMemory",
        "NativeFabric",
        "NativeResponses",
        "NativePlatform",
        "NativeDevices",
    ]
    for i, kind in enumerate(bus["tiles"]):
        if kind in bus.get("adapters", {}):
            actual = adapter_master(
                bus["adapters"][kind], i, bus["edges"][i], manager_ports(out), True
            )
            require(sv.count(actual) == 1, "adapter " + kind)
            sv = sv.replace(actual, "")
        elif kind in TILE_NAMES:
            names.append(TILE_NAMES[kind])
        else:
            raise ValueError("Unsupported tile " + kind)
    for name in dict.fromkeys(names):
        text = re.sub(r"//[^\n]*", "", (out / (name + ".sv")).read_text())
        sv += "\n" + single(text, rf"^module\s+{name}\b[^;]+;") + "\nendmodule\n"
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
    ]
    name, inputs, outputs = views[0]
    return extract(
        sv, "NativeSystem", inputs, outputs, name, slice=True, views=views[1:]
    )
