"""Fetch and Learn service bindings for the upstream GSharePlugin."""

import re

from .logic import Bits, cat, const, map_fields, mux
from .spinal import Memory, Scala, Span, group, lex, log2, split


class Predictor(Scala):
    def member(self, obj, name, args):
        if name == "reversed":
            return cat(*(obj.bit(i) for i in range(obj.width)))
        if name == "andMask":
            return mux(self.expr(args[0]), obj, const(0, obj.width))
        if name == "clearAll":
            return self.m.assign(obj, map_fields(lambda b: const(0, b.width), obj))
        if name == "ctx":
            return obj[args[0][0]]
        if name == "readSync" and isinstance(obj, Memory):
            data = obj.read(self.expr(args[0]))
            return self.call("RegNextWhen", [data, self.expr(args[1])])
        return super().member(obj, name, args)

    def expr(self, xs, target=False):
        if "?" in xs:
            cond, yes, no = split(xs, ("?", "|"))
            return mux(self.expr(cond), self.expr(yes), self.expr(no))
        if xs[0] == "host" and xs[-2] == "getLearnPort":
            return self.env["learn"]
        if xs[0] == "GSHARE_COUNTER" and len(xs) == 2:
            return self.call("cloneOf", [self.env["GSHARE_COUNTER"]])
        if xs[0] in ("this", "readCmd") and len(xs) >= 2 and hasattr(xs[1], "body") and ":=" not in xs:
            return self.local_expr(["receiver", *xs[2:]], {"receiver": self.env[xs[0]][xs[1].body[0]]})
        return super().expr(xs, target)

    def statement(self, line):
        if line[:3] == ["val", "overflow", "="]:
            signal = self.m.signal("overflow", 1)
            self.m.assign(signal, self.expr(line[3:]))
            self.env["overflow"] = signal
            return {"overflow": signal}
        return super().statement(line)


def generate(work, root, options):
    """Bind the plugin to the active fetch pipeline and execute its logic."""
    if not {"with-gshare", "with-boot-mem-init", "with-rvc"}.issubset(options):
        raise ValueError("Expected GShare with compressed fetch and boot initialization")
    params = (root / "Param.scala").read_text()
    site = re.search(r"new prediction.GSharePlugin\s*\(([^)]*)\)", params)[1]
    if int(re.search(r"readAt\s*=\s*(\d+)", site)[1]) != 0:
        raise ValueError("Only the stage-zero prediction interface is bound")
    memory = int(re.search(r"memBytes\s*=\s*(\d+) KiB", site)[1]) * 1024
    history = int(re.search(r"historyWidth\s*=\s*(\d+)", site)[1])
    text = (root / "prediction/GSharePlugin.scala").read_text()
    width = int(re.search(r"counterWidth\s*:\s*Int\s*=\s*(\d+)", text)[1])
    slices = int(options["decoders"]) * 2
    body = group(group(lex(text), "GSharePlugin"), "logic", "val")
    lines = list(split(body, ("\n", ";")))
    vm = Predictor(
        "GSharePlugin",
        memBytes=memory,
        counterWidth=width,
        SLICE_COUNT=slices,
        SLICE_RANGE=Span(1, log2(slices)),
        bootMemClear=True,
        readAsync=False,
        GenerationFlags={"simulation": False},
    )
    m = vm.m
    init = next(stmt for stmt in lines if stmt[0] == "if" and stmt[2] == "words")
    words = vm.env["words"] = vm.expr(init[4:])
    if (width, words, history, slices) != (2, 4096, 12, 4):
        raise ValueError("Incompatible GShare pipeline geometry")
    for line in lines:
        if line[0] == "assert":
            vm.call("assert", [vm.expr(next(split(line[1].body, (",",))))])
    vm.env["hashWidth"] = vm.expr(next(stmt[3:] for stmt in lines if stmt[:2] == ["def", "hashWidth"]))
    vm.env["GSHARE_COUNTER"] = [Bits("", width) for _ in range(slices)]
    hash_expr = next(stmt[4:] for stmt in lines if stmt[:2] == ["def", "gshareHash"])
    vm.functions["gshareHash"] = lambda addr, hist: vm.local_expr(
        hash_expr, {"address": addr, "history": hist, "SLICE_RANGE": {"get": {"high": log2(slices)}}}
    )

    def vector(key, output):
        return [m.port(f"{key}_{i}", width, output) for i in range(slices)]

    def write(prefix, output):
        return {
            "valid": m.port(prefix + "_valid", 1, output),
            "address": m.port(prefix + "_address", log2(words), output),
            "data": vector(prefix + "_data", output),
        }

    vm.env["learn"] = {
        "valid": m.port("learn_valid", 1),
        "taken": m.port("learn_taken", 1),
        "isBranch": m.port("learn_isBranch", 1),
        "history": m.port("learn_history", history),
        "pcOnLastSlice": m.port("learn_pc", 39),
        "GSHARE_COUNTER": vector("learn_counter", False),
    }
    vm.env["mem"] = vm.scope(group(body, "mem", "val"), "mem")
    vm.scope(group(body, "onLearn", "val"), "onLearn")
    vm.statement(next(stmt for stmt in lines if stmt[:2] == ["val", "initializer"]))
    m.assign(m.port("busy", 1, True), vm.env["initializer"]["busy"])

    cmd = {
        "HASH": m.port("hash", log2(words), True),
        "BYPASS": write("write", True),
        "isReady": m.port("ready", 1),
    }
    vm.scope(
        group(body, "readCmd", "val"),
        "readCmd",
        {
            "WORD_PC": m.port("fetch_pc", 39),
            "BRANCH_HISTORY": m.port("fetch_history", history),
            "HASH": cmd["HASH"],
            "this": cmd,
        },
    )
    rsp = group(body, "readRsp", "val")
    read = next(stmt for stmt in split(rsp, ("\n", ";")) if stmt[0] == "def")
    vm.functions["readMem"] = lambda mem: vm.local_expr(read[read.index("=") + 1 :], {"mem": mem})
    vm.functions["KeepAttribute"] = lambda x: x
    bypass = write("bypass", False)
    vm.name = "readData"
    vm.scope(
        rsp,
        "readRsp",
        {
            "BYPASS": bypass,
            "this": {"BYPASS": bypass, "GSHARE_COUNTER": vector("response", True)},
            "HASH": m.port("prev_hash", log2(words)),
            "readCmd": cmd,
        },
    )
    vm.finish(work)
