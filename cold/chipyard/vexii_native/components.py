"""Source bindings for Vexii's arithmetic and Spinal stream constructors."""

import re
from collections import defaultdict

from .logic import binary, const, fold, inv, mux
from .spinal import Scala, group, lex, log2, split


class Component(Scala):
    def __init__(self, name, src, **args):
        super().__init__(name, **args)
        self.src = src

    def shape(self, xs):
        if len(xs) == 1:
            return self.env[xs[0]]
        name, args = xs
        if name == "Bool":
            return 1
        if name in ("Bits", "UInt"):
            return self.expr(args.body)
        i = self.src.index(name)
        keys = [a[0] for a in split(self.src[i + 1].body, (",",))]
        vals = [self.expr(x) for x in split(args.body, (",",))]
        old = self.env
        self.env = {**old, **dict(zip(keys, vals, strict=True))}
        try:
            result = {}
            for stmt in split(group(self.src, name), (";", "\n")):
                i = stmt.index("=")
                result.update(dict.fromkeys(stmt[1:i:2], self.shape(stmt[i + 1 :])))
            return result
        finally:
            self.env = old

    def port(self, xs, key):
        if xs[0] == "Vec":
            elem, size = split(xs[1].body, (",",))
            return [self.port(elem, f"{key}_{i}") for i in range(self.expr(size))]
        direction = xs[0]
        if direction in ("in", "out"):
            return self.m.port(key, self.shape(xs[1:3]), direction == "out")
        if direction in ("slave", "master") and xs[1] == "Stream":
            return self.m.stream(key, self.shape(xs[2].body), direction == "master")
        raise ValueError(f"Unknown port {key}: {xs}")

    def bundle(self, body, prefix):
        result = {}
        for stmt in split(body, (";", "\n")):
            if stmt[0] == "override":
                continue
            if stmt[0] != "val" or stmt[2] != "=":
                raise ValueError(f"Unexpected Bundle member {stmt}")
            result[stmt[1]] = self.port(stmt[3:], prefix + "_" + stmt[1])
        return result


def arithmetic(work, root, options):
    src = lex((root / "misc/DivRadix.scala").read_text())
    radix = re.search(r"var divRadix\s*=\s*(\d+)", (root / "Param.scala").read_text())[1]
    vm = Component("DivRadix", src, width=int(options["xlen"]), radix=int(options.get("div-radix", radix)))
    base = src[src.index("DivRadix") + 4]
    vm.env["radixBits"] = vm.expr(list(split(base.body, (",",)))[1])
    vm.functions["DivIo"] = lambda *args: vm.bundle(group(src, "DivIo"), "io")
    vm.env.update(vm.scope(group(src, "DivComp")))
    vm.scope(group(src, "DivRadix"))
    vm.finish(work)
    src = lex((root / "execute/fpu/FpuSqrt.scala").read_text())
    vm = Component("FpuSqrt", src, mantissaWidth=52 if "with-rvd" in options else 23)
    vm.scope(group(src, "FpuSqrt"))
    vm.finish(work)


def fifo(work, src, name, fields, depth, latency):
    vm = Component(
        name,
        src,
        depth=depth,
        withAsyncRead=latency < 2,
        withBypass=latency == 0,
        allowExtraMsb=True,
        forFMax=False,
        useVec=False,
        dataType=fields,
    )
    vm.scope(group(src, "StreamFifo"))
    vm.finish(work)


def last_beat(vm, stream, channel, bus):
    """Spinal TileLink isLast, using a counter local to the consuming stream."""
    payload = stream["payload"]
    ops = {"A": (0, 1), "C": (5, 7)}[channel]
    data = fold("||", [binary("===", payload["opcode"], op) for op in ops])
    low, high = log2(bus["beatBytes"]), log2(bus["maxTransfer"])
    beat = vm.m.signal("beat", high - low, True, 0)
    limit = const(0, high - low)
    for i in range(low + 1, high + 1):
        limit = mux(binary(">=", payload["size"], i), (1 << (i - low)) - 1, limit)
    last = binary("||", inv(data), binary("===", beat, limit))
    vm.m.assign(beat, mux(last, 0, binary("+", beat, 1)), vm.member(stream, "fire", []))
    return last


def arbitrate(work, src, name, fields, count, spec, bus):
    vm = Component(name, src, portCount=count, dataType=fields, this=None)
    companion = group(src, "StreamArbiter", "object")
    policy = group(companion, "Arbitration", "object")
    locks = group(companion, "Lock", "object")
    strategy = next(p for p in ("lowerFirst", "roundRobin") if "." + p in spec)
    if ".lambdaLock" in spec:
        channel = re.search(r"lambdaLock\[Channel([AC])\]\(_\.isLast\(\)\)", spec)[1]
        body = group(group(src, "StreamArbiterFactory"), "lambdaLock", "def")
        lock = next(x.body for x in body if getattr(x, "kind", "") == "{")
        vm.functions["unlock"] = lambda stream: last_beat(vm, stream, channel, bus)
    else:
        mode = next(p for p in ("noLock", "transactionLock") if "." + p in spec)
        lock = group(locks, "none" if mode == "noLock" else mode, "def")
    vm.functions.update(
        arbitrationFactory=lambda _: vm.scope(group(policy, strategy, "def")),
        lockFactory=lambda _: vm.scope(lock),
    )
    vm.scope(group(src, "StreamArbiter"))
    vm.finish(work)


def factories(path):
    text = re.sub(r"//[^\n]*", "", path.read_text())
    return re.findall(r"StreamArbiterFactory\(\)(.+?)\.(?:on|buildOn|build)\(", text)


def bindings(program):
    # Resolve payloads from the parent expression types, including arrays of
    # prediction metadata. No width or signal list for a plugin is required.
    widths = {}
    count = None
    inputs, payloads = defaultdict(set), defaultdict(dict)
    for line in program.splitlines():
        if "for i in" in line:
            count = int(line.split("until ")[1].split()[0])
        if " = Wire(U" in line or " = Reg(U" in line or " = RegInit(U" in line:
            decl = re.search(r"val (\S+) = \w+\(U(\d+)", line)
            if not decl:
                continue
            name, n = decl.groups()
            widths[name] = int(n)
        if ".io_inputs_" not in line and ".io_push_" not in line:
            continue
        valid = re.match(r"\s*(\w+)\.io_inputs_(\d+)_valid :=", line)
        if valid:
            inputs[valid[1]].add(int(valid[2]))
        match = re.match(r"\s*(\w+)\.io_(?:inputs_0|push)_payload_(\S+) := (.*)", line)
        if not match:
            continue
        key, field, val = match.groups()
        if field in payloads[key]:
            continue
        if val.startswith("mux("):
            val = val.split(", ")[1]
        if val in widths:
            n = widths[val]
        else:
            literal = re.fullmatch(r"\d+\.U\((\d+)\.W\)", val)
            if not literal:
                raise ValueError(f"Unknown payload width for {key}.{field}: {val}")
            n = int(literal[1])
        if "$" in field:
            if count is None or "$" + "{i}" not in field:
                raise ValueError(f"Unsupported payload index {field}")
            for i in range(count):
                payloads[key][field.replace("${i}", str(i))] = n
        else:
            payloads[key][field] = n
    for inst, name in re.findall(r"val (\w+) = Module\((Stream\w+)\)", program):
        if inputs[inst] != set(range(len(inputs[inst]))):
            raise ValueError(f"Missing stream input for {inst}")
        yield inst, name, len(inputs[inst]), payloads[inst]


def generate(work, root, lib, options, bus):
    arithmetic(work, root, options)
    src = lex((lib / "Stream.scala").read_text())
    lsu = root / "execute/lsu/LsuL1Bus.scala"
    mmu = factories(root / "memory/MmuPlugin.scala")
    factory = {
        "FpuUnpackerPlugin": factories(root / "execute/fpu/FpuUnpackerPlugin.scala")[0],
        "streamArbiter": factories(root / "prediction/LearnPlugin.scala")[0],
        "LsuPlugin": factories(root / "execute/lsu/LsuPlugin.scala")[-1],
        "LsuL1Plugin": factories(lsu)[0],
    }
    for inst, name, count, fields in bindings((work / "VexiiRiscv.nch").read_text()):
        plugin = inst.split("_")[0]
        if name.startswith("StreamFifo"):
            if plugin == "PrefetcherRptPlugin":
                text = (root / "execute/lsu/Prefetcher.scala").read_text()
                depth, latency = re.search(r"order.queue\((\d+),\s*latency\s*=\s*(\d+)\)", text).groups()
            elif plugin == "LsuL1Plugin":
                text = lsu.read_text()
                depth = re.search(r"probeInflightMax\s*:\s*Int\s*=\s*(\d+)", text)[1]
                latency = re.search(r"probeInflightMax,\s*latency\s*=\s*(\d+)", text)[1]
            else:
                raise ValueError(inst)
            fifo(work, src, name, fields, int(depth), int(latency))
        else:
            spec = mmu[int("invalidate" in inst)] if plugin == "MmuPlugin" else factory[plugin]
            arbitrate(work, src, name, fields, count, spec, bus)
    from . import tilelink

    return tilelink.generate(work, root, lib, src, bus)
