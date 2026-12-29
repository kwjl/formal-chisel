"""Elaborate NativeSystem named connections into the Lean cycle function."""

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
    ready = re.sub(r"\s+", "", single(sv, r"^  assign ready = ([^;]+);$"))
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
    # Resolve inputs by their connected net. The only strings copied to
    # Lean are fixed expressions from this table, never raw RTL.
    nets = {s: "d." + s for s in ("valid", "address", "wmask", "wdata", "tag")}
    nets.update(
        {
            "reset": "rst",
            "1'b0": "false",
            "device_error": "d.deviceError",
            "device_rdata": "d.deviceData",
        }
    )

    def drive(net, value):
        require(net not in nets and re.fullmatch(r"\w+", net), "driver " + net)
        nets[net] = value

    def read(net):
        if net.endswith("&&!pause"):
            return f"({read(net[:-8])} && !{read('pause')})"
        require(net in nets, "undriven " + net)
        return nets[net]

    code = ["  let i0 := { d.external with clock := true, reset := rst }"]
    for port in ("ready", "resp_valid", "resp_tag", "resp_data", "resp_error"):
        drive(master["io_" + port], f"(Memory.io_{port} x.q i0)")
    code.append(
        "  let b0 : Responses.Inputs := {\n    clock := true, reset := rst, ready := false,"
    )
    code.append("    mem_valid := false, rdata := 0, error := false,")
    code.append(
        "    "
        + ",\n    ".join(
            f"{p} := {read(p)}"
            for p in [
                "valid",
                "address",
                "wmask",
                "tag",
                "mem_resp_valid",
                "mem_resp_tag",
                "mem_resp_data",
                "mem_resp_error",
            ]
        )
        + " }"
    )
    for p in ("pause", "refill_address", "refill_valid"):
        drive(p, f"(Responses.{p} x.r b0)")
    cpins = {
        "reset": "reset",
        "valid": "io_valid",
        "addr": "io_address",
        "mask": "io_wmask",
        "memReady": "io_mem_ready",
        "memError": "io_mem_error",
        "data": "io_mem_rdata",
        "fill": "io_refill_valid",
        "returning": "io_refill_address",
        "deviceData": "io_device_rdata",
        "deviceError": "io_device_error",
    }
    cache = {k: read(platform[p]) for k, p in cpins.items()}
    for p in ("reset", "valid", "memReady", "memError", "fill"):
        cache[p] = "BitVec.ofBool " + cache[p]
    cache.update(bootData="d.rom", writeData=read(master["io_wdata"]))
    code.append(
        "  let c : Cache.Inputs := {\n    "
        + ",\n    ".join(f"{k} := {v}" for k, v in cache.items())
        + " }"
    )
    code.append("  let y := Cache.ports x.s c")
    for pin, name in (
        ("ready", "ready"),
        ("error", "error"),
        ("mem_valid", "memValid"),
    ):
        drive(platform["io_" + pin], f"(decide (y.{name} = 1))")
    drive(platform["io_rdata"], "y.rdata")
    drive("ready", read(ready))
    code.append(
        "  let b := { b0 with\n    "
        + ",\n    ".join(
            f"{k} := {read(k)}" for k in ("ready", "mem_valid", "error", "rdata")
        )
        + " }"
    )
    drive("mem_resp_ready", "(Responses.mem_resp_ready x.r b)")
    code.append(
        "  let i := { i0 with\n    "
        + ",\n    ".join(
            f"io_{k} := {read(master['io_' + k])}"
            for k in ("valid", "address", "wmask", "wdata", "tag", "resp_ready")
        )
        + " }"
    )
    code.append("  ⟨c,b,i⟩")
    template = (FORMAL / "Wiring.lean.in").read_text()
    paths = routes(out, sv, bus, {"sources": sources, "wt": int(param[3], 16)})
    return template.replace("@nets@", "\n".join(code)).replace("@routes@", paths)
