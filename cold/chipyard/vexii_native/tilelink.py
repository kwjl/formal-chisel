"""Spinal TileLink library types, stream methods and fabric elaboration."""

import re
from copy import deepcopy

from .components import Component, arbitrate, factories
from .logic import Bits, Module, binary, const, fold, inv, map_fields
from .spinal import Group, Span, group, lex, log2, split


def endpoint(prefix, shape, m=None, master=False):
    def field(name, n, output):
        return m.port(name, n, output) if m else Bits(name, n)

    result = {}
    for ch, fields in shape.items():
        name = prefix + "_" + ch
        out = master == (ch in "ace")
        result[ch] = {
            "valid": field(name + "_valid", 1, out),
            "ready": field(name + "_ready", 1, not out),
            "payload": {k: field(name + "_payload_" + k, n, out) for k, n in fields.items()},
        }
    return result


def connect(m, src, dst):
    if src.keys() != dst.keys():
        raise ValueError("Incompatible TileLink endpoints")
    for ch in src:
        a, b = (src[ch], dst[ch]) if ch in "ace" else (dst[ch], src[ch])
        if a["payload"].keys() != b["payload"].keys():
            raise ValueError(f"Incompatible TileLink payloads {a.keys()}, {b.keys()}")
        m.assign(b["valid"], a["valid"])
        m.assign(a["ready"], b["ready"])
        m.assign(b["payload"], a["payload"])


def parameters(shape):
    width = shape["d"]["data"]
    sw = shape["a"].get("source", 0)
    return {
        "shape": shape,
        "withBCE": "c" in shape,
        "m": {"sourceWidth": sw},
        "sourceWidth": sw,
        "dataWidth": width,
        "dataBytesLog2Up": log2(width // 8),
        "dataBytes": width // 8,
    }


def merged(nodes):
    result = {}
    for node in nodes:
        for ch, fields in node["shape"].items():
            payload = result.setdefault(ch, {})
            for key, n in fields.items():
                payload[key] = max(n, payload.get(key, 0))
    width = log2(len(nodes)) + max(node["sourceWidth"] for node in nodes)
    for fields in result.values():
        if "source" in fields:
            fields["source"] = width
    return parameters(result)


def context(work, src, idwidth, width):
    name = "ContextAsyncBufferFull"
    vm = Component(name, src, idWidth=idwidth, contextType=Bits("", width))
    m = vm.m
    vm.env["io"] = {
        "add": m.stream("io_add", {"id": idwidth, "context": width}, False),
        "remove": {
            "valid": m.port("io_remove_valid", 1),
            "payload": {"id": m.port("io_remove_payload_id", idwidth)},
        },
        "query": {"id": m.port("io_query_id", idwidth), "context": m.port("io_query_context", width, True)},
    }
    vm.scope(group(src, name))
    vm.finish(work)
    return vm.env["io"]


class TileLink(Component):
    def __init__(self, name, lib, work, **kwargs):
        self.work = work
        self.lib = lib / "bus/tilelink"
        super().__init__(name, lex((self.lib / (name + ".scala")).read_text()), **kwargs)

    def port(self, xs, key):
        if xs[0] == "Vec":
            return [endpoint(f"{key}_{i}", p["shape"], self.m) for i, p in enumerate(self.env["upsNodes"])]
        if xs[0] in ("master", "slave") and xs[1].body[0] == "Bus":
            p = self.expr(xs[1].body[1].body)
            return endpoint(key, p["shape"], self.m, xs[0] == "master")
        return super().port(xs, key)

    def member(self, obj, name, args):
        if name == "withSourceOffset":
            offset, width = [self.expr(a) for a in args]
            local_width = obj["a"]["payload"].get("source", Bits("", 0)).width
            self.routes.append(
                {"offset": offset, "width": width, "count": 1 << local_width, "coherent": "c" in obj}
            )
            bus = dict(obj, p={"withBCE": "c" in obj})
            for ch in "ac":
                if ch in obj:
                    fields = obj[ch]["payload"]
                    source = fields.get("source", Bits("", 0)).resize(width)
                    bus[ch] = dict(obj[ch], payload=dict(fields, source=binary("|", source, offset)))
            return bus
        if name == "toBusParameter":
            return obj
        if name == "copy" and args == [["withDataA", "=", "false"]]:
            return {
                k: Bits("", v) for k, v in obj["shape"]["a"].items() if k not in ("mask", "data", "corrupt")
            }
        if name in ("withData", "withMask", "withDenied", "withSink"):
            return name[4:].lower() in obj["payload"]
        if name in ("maskNull", "sinkNull", "deniedNull", "source", "sink") and "payload" in obj:
            return obj["payload"].get(name.removesuffix("Null"), Bits("", 0))
        if name == "isLast":
            # A size field too small to encode a second beat. Handles the
            # noncoherent, single-transfer MMIO node of WidthAdapter.
            if (1 << obj["payload"]["size"].width) - 1 > log2(obj["payload"]["data"].width // 8):
                raise ValueError("Multibeat width conversion")
            return const(1)
        if name == "size" and isinstance(obj, Span):
            return obj.high - obj.low + 1
        if name == "haltWhen":
            run = inv(self.expr(args[0]))
            ready = self.signal(1)
            self.m.assign(obj["ready"], binary("&&", ready, run))
            return dict(obj, valid=binary("&&", obj["valid"], run), ready=ready)
        if name == "bind":
            src = group(self.context_src, "ContextAsyncBufferBase")
            io = next(x.body for x in src if isinstance(x, Group) and x.kind == "{")
            bindings = dict(zip(("aHalt", "a", "d"), map(self.expr, args), strict=True))
            return self.scope(group(io, "bind", "def"), bindings={**obj, **bindings})
        return super().member(obj, name, args)

    def call(self, name, args):
        if name == "ChannelA":
            return args[0]
        if name == "ctxBuffer":
            self.context_src = lex((self.lib / "ContextBuffer.scala").read_text())
            io = context(self.work, self.context_src, args[0], args[1].width)
            self.m.instance("ctx", "ContextAsyncBufferFull")
            return {"io": map_fields(lambda b: Bits("ctx." + b.code, b.width), io)}
        return super().call(name, args)

    def expr(self, xs, target=False):
        if xs[0] == "StreamArbiterFactory":
            spec = next(self.specs)
            fields, count = split(xs[-1].body, (",",))
            channel = fields[0][-1].lower()
            shape = self.env["obp"]["shape"][channel]
            n = self.expr(count)
            name = f"StreamArbiter_{self.arb_id}"
            self.arb_id += 1
            arbitrate(self.work, self.streams, name, shape, n, spec, self.bus)
            inst = self.prefix + "arbiter"
            self.m.instance(inst, name)
            ports = endpoint(inst + ".io", {**{f"inputs_{i}": shape for i in range(n)}, "output": shape})
            return {"io": {"inputs": [ports[f"inputs_{i}"] for i in range(n)], "output": ports["output"]}}
        if xs[0] == "new" and xs[1] in ("ChannelUpSizer", "ChannelDownSizer"):
            body = group(group(self.src, "WidthAdapter"), xs[1])
            keys = ("src", "dst", "sel" if xs[1] == "ChannelUpSizer" else "offset")
            args = dict(zip(keys, map(self.expr, split(xs[2].body, (",",))), strict=True))
            return self.scope(body, self.name, args)
        if xs[:5] == ["Opcode", ".", "A", ".", "isPut"]:
            opcode = self.expr(xs[5].body)
            return fold("||", [binary("===", opcode, v) for v in (0, 1)])
        if xs[:5] == ["Opcode", ".", "D", ".", "fromA"]:
            opcode = self.expr(xs[5].body)
            return fold("||", [binary("===", opcode, v) for v in (0, 1, 4, 5)])
        return super().expr(xs, target)

    def statement(self, line):
        # A Bool literal with a later setWhen becomes a driven wire.
        if line[:3] == ["val", "iaHalt", "="]:
            wire = self.m.signal("iaHalt", 1)
            self.m.assign(wire, self.expr(line[3:]))
            self.env["iaHalt"] = wire
            return {"iaHalt": wire}
        if line[:2] == ["def", "ratio"]:
            self.env["ratio"] = self.expr(line[3:])
            return {}
        return super().statement(line)


def plugins(root, work):
    src = (root / "Generate.scala").read_text().split("object GenerateTilelink ", 1)[1]
    src = src.split("val patcher", 1)[0]
    fiber = (root / "soc/TilelinkVexiiRiscvFiber.scala").read_text()
    active = (work / "VexiiRiscv.nch").read_text()
    links = {}
    for plugin, bus in re.findall(r"new (\w+TileLinkPlugin)\((\w+)\)", fiber):
        shape = {}
        for prefix, ch, field, n in re.findall(
            r"(?:input|output) (" + plugin + r"_\w+)_([abcde])_payload_(\w+): U(\d+)", active
        ):
            shape.setdefault(ch, {})[field] = int(n)
            links[bus] = (prefix, shape)
    return [links[b] for b in re.findall(r"mem\.node\s*<<\s*cpu\.(\w+)", src)]


def generate(work, root, lib, streams, bus):
    clients = plugins(root, work)
    nodes = []
    for _, shape in clients:
        p = parameters(shape)
        if p["dataBytes"] != bus["beatBytes"]:
            enlarged = deepcopy(shape)
            for fields in enlarged.values():
                for key, n in (("mask", bus["beatBytes"]), ("data", 8 * bus["beatBytes"])):
                    if key in fields:
                        fields[key] = n
            q = parameters(enlarged)
            vm = TileLink("WidthAdapter", lib, work, ip=p, op=q)
            vm.scope(group(vm.src, "WidthAdapter"))
            vm.finish(work)
            p = q
        nodes.append(p)
    down = merged(nodes)
    vm = TileLink("Arbiter", lib, work, upsNodes=nodes, downNode=down)
    vm.routes = []
    vm.streams, vm.bus, vm.arb_id = streams, bus, 6
    vm.specs = iter(factories(vm.lib / "Arbiter.scala"))
    vm.scope(group(vm.src, "Arbiter"))
    vm.finish(work)

    generate_tile(work, root, lib, clients, nodes, down)
    return vm.routes


def generate_tile(work, root, lib, clients, nodes, down):
    text = (root / "Generate.scala").read_text().split("object GenerateTilelink ", 1)[1]
    text = text.split("val report", 1)[1].split("for(m <- report", 1)[0]
    name = re.search(r'setDefinitionName\("(\w+)"\)', text)[1]
    vm = TileLink("Bus", lib, work)
    m = vm.m = Module(name)
    m.instance("cpu", "VexiiRiscv")
    m.instance("fabric", "Arbiter")
    for i, ((prefix, shape), node) in enumerate(zip(clients, nodes, strict=True)):
        client = endpoint("cpu." + prefix, shape)
        if shape != node["shape"]:
            adapter = f"adapter_{i}"
            m.instance(adapter, "WidthAdapter")
            connect(m, client, endpoint(adapter + ".io_up", shape))
            client = endpoint(adapter + ".io_down", node["shape"])
        connect(m, client, endpoint(f"fabric.io_ups_{i}", node["shape"]))

    interrupts = re.findall(r"cpu\.priv\.get\.(\w+) << (\w+); in\((\w+)\.flag\)", text)
    for key, wire, port in interrupts:
        kind = {"t": "timer", "s": "software", "e": "external"}[key[1]]
        if wire != port:
            raise ValueError("Interrupt node not connected to external input")
        m.assign(
            Bits(f"cpu.PrivilegedPlugin_logic_harts_0_int_{key[0]}_{kind}", 1), m.port(port + "_flag", 1)
        )
    m.assign(Bits("cpu.PrivilegedPlugin_logic_rdtime", 64), 0)
    if "p.api.harts(0).hartId.toIo" in text:
        m.assign(Bits("cpu.PrivilegedPlugin_api_harts_0_hartId", 32), m.port("hartId", 32))
    memory = endpoint("mem_node_bus", down["shape"], m, True)
    if "out(memA.compliantMask())" in text:
        # Apply the original mask patch to the final negotiated A stream.
        payload = memory["a"]["payload"]
        mask = payload["mask"]
        payload["mask"] = m.signal("nonCompliant", mask.width)
        body = group(group(vm.src, "ChannelA"), "compliantMask", "def")
        *stmts, last = split(body, (";", "\n"))
        vm.env.update(payload, this=payload, p=dict(down, sizeWidth=payload["size"].width))
        for stmt in stmts:
            vm.statement(stmt)
        m.assign(mask, vm.expr(last))
    connect(m, endpoint("fabric.io_down", down["shape"]), memory)
    vm.finish(work)
