"""Native evaluation of Spinal execution areas and bit-vector expressions."""

from .decoding import Decoding
from .logic import Bits, binary, cat, const, fold, inv, mux, oh_to_uint
from .spinal import Group, Part, Scala, group, lex, split


class Datapath(Scala):
    def call(self, name, args):
        if name == "Seq":
            return args
        if name == "B" and args and isinstance(args[0], tuple):
            fields = []
            for span, x in args:
                n = span.high - span.low + 1
                if x.width == 1:
                    x = cat(*([x] * n))
                if n != x.width:
                    raise ValueError("Unexpected bit field")
                fields.append((span.low, x))
            return cat(*(v for _, v in sorted(fields, reverse=True)))
        if name == "S":
            return const(*args)
        if name == "KeepAttribute":
            return args[0]
        return super().call(name, args)

    def member(self, obj, name, args):
        if name == "andMask":
            return mux(self.expr(args[0]), obj, const(0, obj.width))
        if name == "reversed":
            return cat(*(obj.bit(i) for i in range(obj.width)))
        if name == "assignDontCare":
            self.m.assign(obj, 0)
            return obj
        if name == "map" and args[0][0] == "U":
            cast = args[0][1]

            def convert(x):
                return self.local_expr(["U", Group("(", ["arg", *cast.body[1:]])], {"arg": x})

            return [convert(x) for x in obj]
        return super().member(obj, name, args)

    def expr(self, xs, target=False):
        if not xs:
            raise ValueError("Missing expression in datapath")
        if "?" in xs and ":=" not in xs:
            i = xs.index("?")
            sep = xs.index("|", i + 1)
            return mux(self.expr(xs[:i]), self.expr(xs[i + 1 : sep]), self.expr(xs[sep + 1 :]))
        if isinstance(xs[0], str) and xs[0].startswith('B"'):
            raw = xs[0][2:-1].replace("_", "")
            return self.local_expr(["literal", *xs[1:]], {"literal": const(int(raw, 2), len(raw))})
        if len(xs) == 1 and isinstance(xs[0], Group) and xs[0].kind == "{":
            *statements, last = split(xs[0].body, ("\n", ";"))
            old = self.env
            self.env = old.copy()
            try:
                for line in statements:
                    self.statement(line)
                return self.expr(last)
            finally:
                self.env = old
        return super().expr(xs, target)

    def statement(self, line):
        if line[0] == "def" and line[2] == "=":
            self.env[line[1]] = self.expr(line[3:])
            return {}
        if line[0] == "switch":
            selector = self.expr(line[1].body)
            default = []
            seen = []
            for stmt in split(line[2].body, ("\n", ";")):
                if stmt[0] == "if":
                    if not self.expr(stmt[1].body):
                        continue
                    stmt = stmt[2:]
                if stmt[0] == "default":
                    default = stmt[1].body
                elif stmt[0] == "is":
                    match = binary("===", selector, self.expr(stmt[1].body))
                    self.guarded(match, stmt[2].body)
                    seen.append(match)
                else:
                    raise ValueError(f"Unsupported switch clause {stmt[0]}")
            self.guarded(inv(fold("||", seen)), default)
            return {}
        return super().statement(line)

    def guarded(self, enable, body):
        self.m.emit(f"when ({enable}) {{")
        self.m.level += 1
        self.scope(body)
        self.m.level -= 1
        self.m.emit("}")


def decompress(work, root, options):
    """Elaborate the RVC switch, including RV32/64 and F/D host conditionals."""
    src = lex((root / "riscv/Rvc.scala").read_text())
    decoder = group(group(src, "RvcDecompressor", "object"), "apply", "def")
    vm = Datapath(
        "RvcDecompressor", xlen=int(options["xlen"]), rvf="with-rvf" in options, rvd="with-rvd" in options
    )
    vm.env["i"] = vm.m.port("instruction", 16)

    def bundle():
        record = Scala("Bundle").scope(group(src, "DecompressedInstruction"))
        return {k: vm.m.port(k, v.width, True) for k, v in record.items()}

    vm.functions["DecompressedInstruction"] = bundle
    vm.scope(decoder)
    vm.finish(work)


class Signed(Bits):
    pass


def tree(items, combine):
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    return combine(tree(items[:mid], combine), tree(items[mid:], combine))


class Area(Datapath):
    """Execute el.Execute areas with source, decoder and writeback services.

    Use a named signal for every local hardware val. This preserves Spinal's
    late connections (a slice assigned under when can affect earlier reads).
    """

    def __init__(self, name, **bindings):
        super().__init__(name, **bindings)
        self.guards = []
        self.values = {}

    def call(self, name, args):
        if name == "B" and len(args) > 1 and isinstance(args[1], tuple):
            n, *pairs = args
            fields = [None] * n
            for span, value in pairs:
                if span == "default":
                    fields = [value if b is None else b for b in fields]
                else:
                    for i in range(span.low, span.high + 1):
                        fields[i] = value if value.width == 1 else value.bit(i - span.low)
            return cat(*reversed(fields))
        if name == "S":
            x = const(*args)
            return Signed(x.code, x.width)
        if name == "CountOne":
            x = args[0]
            return tree([x.bit(i) for i in range(x.width)], lambda a, b: binary("+^", a, b))
        if name == "MuxOH" and isinstance(args[0], Bits):
            return self.select(oh_to_uint(args[0]), list(enumerate(args[1])), False)
        return super().call(name, args)

    def select(self, sel, pairs, dc):
        out = const(0, pairs[0][1].width) if dc else pairs[-1][1]
        for idx, value in reversed(pairs if dc else pairs[:-1]):
            out = mux(binary("===", sel, idx), value, out)
        return out

    def member(self, obj, name, args):
        if name == "lsb":
            return obj.bit(0)
        if isinstance(obj, tuple) and name.startswith("_"):
            return obj[int(name[1:]) - 1]
        if name in ("map", "filter") and args[0][0] == "_" and obj and isinstance(obj[0], tuple):
            result = []
            for item in obj:
                value = self.local_expr(args[0], {"_": item})
                if name == "map":
                    result.append(value)
                elif value:
                    result.append(item)
            return result
        if name == "get" and isinstance(obj, int):
            return obj
        if name == "asSInt":
            return Signed(obj.code, obj.width)
        if name == "asBools":
            return [obj.bit(i) for i in range(obj.width)]
        if name == "reverse":
            return obj[::-1]
        if name == "subdivideIn" and args[0][-1] == "bit":
            w = self.expr(args[0])
            if obj.width % w:
                raise ValueError("Integral chunks required")
            return [obj.slice(i + w - 1, i) for i in range(0, obj.width, w)]
        if name == "rotateRight":
            amt = self.expr(args[0])
            return Bits(f"bits(dshr(cat({obj}, {obj}), {amt}), {obj.width - 1}, 0)", obj.width)
        if name in ("mux", "muxDc"):
            choices = [self.expr(a) for a in args]
            if not isinstance(choices[0], tuple):
                return mux(obj, *choices)
            return self.select(obj, choices, name == "muxDc")
        if name == "reduceBalancedTree":
            a, op, b = args[0]
            if (a, b) != ("_", "_"):
                raise ValueError("Expected binary reduction")
            return tree(obj, lambda a, b: binary(op, a, b))
        return super().member(obj, name, args)

    def op(self, op, lhs, rhs):
        if op in ("==", "!=") and isinstance(lhs, tuple) and isinstance(rhs, tuple):
            return (lhs == rhs) == (op == "==")
        if op == ">>" and isinstance(lhs, Signed) and isinstance(rhs, Bits):
            return Bits(f"asUInt(dshr(asSInt({lhs}), {rhs}))", lhs.width)
        if op != ":=":
            return super().op(op, lhs, rhs)
        if isinstance(lhs, Part):
            sig, span = lhs.signal, lhs.span
            hi, lo = span.high, span.low
            prev = self.values[sig]
            if isinstance(rhs, tuple) and rhs[0] == "default":
                rhs = cat(*([rhs[1]] * (hi - lo + 1)))
            rhs = cat(prev.slice(sig.width - 1, hi + 1), const(rhs, hi - lo + 1), prev.slice(lo - 1, 0))
            lhs = sig
        value = const(rhs, lhs.width)
        if self.guards:
            value = mux(fold("&&", self.guards), value, self.values[lhs])
        self.m.assign(lhs, value)
        self.values[lhs] = value
        return lhs

    def expr(self, xs, target=False):
        if xs[:3] == ["Vec", ".", "tabulate"]:
            count = self.expr(xs[3].body)
            key, arrow, *body = [t for t in xs[4].body if t != "\n"]
            if arrow != "=>":
                raise ValueError("Expected tabulation function")
            return [self.local_expr(body, {key: i}) for i in range(count)]
        if xs[0] == "Mux" and isinstance(xs[1], Group) and xs[1].kind == "[":
            return self.expr(["Mux", *xs[2:]])
        if "#*" in xs:
            pos = xs.index("#*")
            return cat(*([self.expr(xs[:pos])] * self.expr(xs[pos + 1 :])))
        return super().expr(xs, target)

    def scope(self, body, *args, **kwargs):
        # Scala permits a newline between a host conditional and its body.
        body = [t for i, t in enumerate(body) if not (t == "\n" and i >= 2 and body[i - 2] == "if")]
        return super().scope(body, *args, **kwargs)

    def statement(self, line):
        if line[0] == "def" and isinstance(line[2], Group):
            params = [p[0] for p in split(line[2].body, (",",))]
            expr = line[line.index("=") + 1 :]
            self.functions[line[1]] = lambda *args: self.local_expr(
                expr, dict(zip(params, args, strict=True))
            )
            return {}
        if line[0] == "when":
            self.guards.append(self.expr(line[1].body))
            try:
                self.scope(line[2].body)
            finally:
                self.guards.pop()
            return {}
        if len(line) == 4 and isinstance(line[1], Group) and line[2:] == [":=", "True"]:
            # Dynamic single-bit set, preserving the other bits.
            idx = self.expr(line[1].body)
            if isinstance(idx, Bits):
                sig = self.expr(line[:1])
                bit = self.op("|<<", const(1, sig.width), idx)
                self.op(":=", sig, binary("|", self.values[sig], bit))
                return {}
        result = super().statement(line)
        if line[0] == "val":
            for k, v in result.items():
                if isinstance(v, Bits) and "= Reg" not in self.m.decls.get(v.code, ""):
                    wire = self.signal(v.width)
                    self.op(":=", wire, v)
                    self.env[k] = result[k] = wire
        return result


class Execute(Area):
    def __init__(self, xlen):
        super().__init__(
            "IntegerLane",
            Riscv={"XLEN": xlen},
            with_slli_uw=True,
            SrcStageables={},
            RS1="RS1",
            RS2="RS2",
            IntRegFile="integer",
        )
        self.env["srcp"] = {
            k: self.m.port(k, 1 if k == "LESS" else xlen) for k in ("SRC1", "SRC2", "LESS", "ADD_SUB")
        }
        self.functions["this"] = lambda x: x
        regs = {key: self.m.port(key, xlen) for key in ("RS1", "RS2")}
        self.functions["el"] = lambda rf, reg: regs[reg] if rf == "integer" else None
        self.functions["SInt"] = self.signal

    def plugin(self, source, plugin, decoder):
        cls = group(source, plugin)
        logic = group(cls, "logic", "val")
        name = plugin.removesuffix("Plugin")
        self.prefix = name + "_"
        xlen = self.env["Riscv"]["XLEN"]
        env = {
            "SEL": self.m.port(name + "_SEL", 1),
            "wb": {
                "valid": self.m.port(name + "_valid", 1, True),
                "payload": self.m.port(name + "_payload", xlen, True),
            },
        }
        if any(source[i : i + 2] == ["object", plugin] for i in range(len(source) - 1)):
            companion = group(source, plugin, "object")
        else:
            companion = []
        bodies = [
            stmt[-1].body
            for stmt in split(logic, ("\n", ";"))
            if stmt[2:7] == ["=", "new", "el", ".", "Execute"]
        ]
        for stmt in split([*companion, "\n", *cls], ("\n", ";")):
            if stmt[0] != "val":
                continue
            if "SpinalEnum" in stmt:
                entries = next(split(stmt[-1].body, ("\n", ";")))
                names = entries[1 : entries.index("=") : 2]
                env[stmt[1]] = dict(zip(names, range(len(names))))
            if "Payload" not in stmt:
                continue
            ty = stmt[-1].body
            width = (
                (len(env[ty[0]]) - 1).bit_length()
                if ty[0] in env
                else (1 if ty[0] == "Bool" else self.expr(ty[1].body))
            )
            for field in stmt[1 : stmt.index("=") : 2]:
                key = name + "_" + field
                produced = any(
                    line[:2] == [field, ":="] for body in bodies for line in split(body, ("\n", ";"))
                )
                env[field] = self.m.signal(key, width) if produced else self.m.port(key, width)
        if not bodies:
            raise ValueError("Missing execution area for " + plugin)
        decoder.register(self, plugin, logic, env)
        for body in bodies:
            self.scope(body, bindings=env)
        if any(v not in self.values for v in env["wb"].values()):
            raise ValueError("Incomplete writeback for " + plugin)


def integer(work, root, options):
    if "with-rvZb" not in options:
        raise ValueError("The integer lane requires the Zb plugins")
    vm = Execute(int(options["xlen"]))
    decoder = Decoding(root, options)
    for plugin in ("IntAluPlugin", "BarrelShifterPlugin"):
        vm.plugin(lex((root / f"execute/{plugin}.scala").read_text()), plugin, decoder)
    zb = lex((root / "execute/Bitmanip.scala").read_text())
    make = group(group(zb, "ZbPlugin", "object"), "make", "def")
    plugins = make[make.index("Seq") + 1].body
    for construction in split(plugins, (",",)):
        vm.plugin(zb, construction[1], decoder)
    vm.finish(work)
    sources(work, root, options, decoder.keys)
    return decoder.emit(work)


def load_store(work, root, options):
    """Bind the LSU service handles and evaluate its instantiated Areas."""
    xlen = int(options["xlen"])
    vm = Area("AtomicAlu")
    vm.env.update(
        UOP=vm.m.port("instruction", 32),
        srcBuffer=vm.m.port("memory", xlen),
        IntRegFile="int",
        riscv={"RS2": "RS2"},
        l1={"SIZE": vm.m.port("size", 2)},
    )
    operand = vm.m.port("operand", xlen)
    vm.functions["elp"] = lambda rf, reg: {("int", "RS2"): operand}[rf, reg]
    lsu = root / "execute/lsu"
    lsu_plugin = lex((lsu / "LsuPlugin.scala").read_text())

    def constructors(tree):
        for i, token in enumerate(tree):
            if isinstance(token, Group):
                if tree[i - 2 : i] == ["new", "AtomicAlu"]:
                    yield token.body
                else:
                    yield from constructors(token.body)

    (src,) = constructors(lsu_plugin)
    args = {p[0]: vm.expr(p[2:]) for p in split(src, (",",))}
    area = vm.scope(group(lex((root / "riscv/Rvi.scala").read_text()), "AtomicAlu"), bindings=args)
    vm.m.assign(vm.m.port("data", xlen, True), area["result"])
    vm.finish(work)

    logic = group(group(lex((lsu / "LsuL1Plugin.scala").read_text()), "LsuL1Plugin"), "logic", "val")
    cls = group(logic, "PriorityArea")
    for path, component in [
        (("refill", "read"), "RefillArbiter"),
        (("writeback", "read"), "VictimArbiter"),
        (("writeback", "write"), "WriteArbiter"),
    ]:
        block = logic
        for name in path:
            block = group(block, name, "val")
        init = next(line for line in split(block, ("\n", ";")) if line[:2] == ["val", "arbiter"])
        if init[3:5] != ["new", "PriorityArea"]:
            raise ValueError("Unsupported L1 arbiter")
        vm = Area(component)
        n = int(options[f"lsu-l1-{path[0]}-count"])
        if n != 4:
            raise ValueError("Unexpected LSU slot count")
        fields = {"valid": 1, "priority": n - 1}
        if component == "RefillArbiter":
            fields.update(cmdSent=1, victim=n)
        elif component == "VictimArbiter":
            fields.update(readCmdDone=1)
        else:
            fields.update(victimBufferReady=1, writeCmdDone=1)
        slots = [{key: vm.m.port(f"slot{i}_{key}", width) for key, width in fields.items()} for i in range(n)]
        area = vm.scope(cls, bindings={"slots": vm.local_expr(init[5].body, {"slots": slots})})
        vm.m.assign(area["lock"], 0, vm.m.port("releaseLock", 1))
        for key in ("oh", "hit", "sel"):
            vm.m.assign(vm.m.port("out_" + key, area[key].width, True), area[key])
        vm.finish(work)


class Sources(Area):
    """Host collections and curried helpers in the SrcPlugin operand services."""

    def member(self, obj, name, args):
        if name == "nonEmpty":
            return bool(obj)
        if name == "resize" and isinstance(obj, Signed):
            n = self.expr(args[0])
            if n > obj.width:
                return Bits(f"asUInt(pad(asSInt({obj}), {n}))", n)
        if name == "muxListDc":
            return self.select(obj, self.expr(args[0]), True)
        if name == "map" and "case" in args[0]:
            choices = {}
            for case in split(args[0], ("case",)):
                if "=>" in case:
                    i = case.index("=>")
                    choices[self.expr(case[:i])] = [t for t in case[i + 1 :] if t != "\n"]
            return [self.expr(choices[k]) for k in obj]
        if name == "mux" and isinstance(obj, bool):
            return self.expr(args[0 if obj else 1])
        return super().member(obj, name, args)

    def expr(self, xs, target=False):
        if xs[:2] == ["new", "IMM"]:
            scope = self.env
            self.env = dict(scope, instruction=self.expr(xs[2].body))
            try:
                result = {}
                for line in split(self.imm, ("\n", ";")):
                    self.statement(line)
                    result[line[1]] = self.env[line[1]]
                return result
            finally:
                self.env = scope
        if xs[0] == "ifElseMap":
            value = self.expr(xs[2].body)
            return value if self.expr(xs[1].body) else self.local_expr(xs[3].body, {"_": value})
        if xs[0] == "if" and "else" in xs:
            i = xs.index("else")
            return self.expr(xs[2:i] if self.expr(xs[1].body) else xs[i + 1 :])
        if any(t in xs for t in ("muxListDc", "mux")) and any(
            isinstance(t, Group) and t.kind == "[" for t in xs
        ):
            xs = [t for t in xs if not (isinstance(t, Group) and t.kind == "[")]
        if isinstance(xs[0], str) and xs[0].startswith('U"x'):
            digits = xs[0][3:-1]
            return const(int(digits, 16), 4 * len(digits))
        return super().expr(xs, target)

    def scope(self, body, *args, **kwargs):
        body = [
            t
            for i, t in enumerate(body)
            if not (t == "\n" and (body[i - 1] == "=" or body[i + 1 : i + 2] == ["else"]))
        ]
        return super().scope(body, *args, **kwargs)


def sources(work, root, options, keys):
    """Instantiate SrcPlugin for the active integer layers and LSU source keys."""
    plugin = group(lex((root / "execute/SrcPlugin.scala").read_text()), "SrcPlugin")
    logic = group(plugin, "logic", "val")
    xlen = int(options["xlen"])
    params = (root / "Param.scala").read_text()
    if "var relaxedSrc = true" not in params or "stressed-src" in options:
        raise ValueError("Unregistered source stage")
    for store in (False, True):
        vm = Sources(
            "StoreSources" if store else "Sources",
            Riscv={"XLEN": xlen},
            relaxedRs=True,
            PHYSICAL_WIDTH=32,
            VIRTUAL_WIDTH=39,
            RS1="RS1",
            RS2="RS2",
            IntRegFile="integer",
        )
        opkeys = keys["Op"]
        sk = {"Op": {k: k for k in opkeys}}
        for src in ("SRC1", "SRC2"):
            items = keys[src] + (["S"] if src == "SRC2" and store else [])
            sk[src] = {k: k for k in [*items, "S"] if src == "SRC2" or k != "S"}
            enum = {k: const(i, (len(items) - 1).bit_length()) for i, k in enumerate(items)}
            vm.env[src.lower() + "Keys"] = items
            vm.env[src.lower() + "ToEnum"] = enum
            vm.env[src + "_CTRL"] = vm.m.port("ctrl" + src[-1], (len(items) - 1).bit_length())
            vm.env[src] = vm.m.port("value" + src[-1], xlen, True)
        regs = {key: vm.m.port(key, xlen) for key in ("RS1", "RS2")}
        vm.functions["eu"] = lambda rf, reg: regs[reg]
        vm.functions["down"] = vm.functions["this"] = lambda x: x
        vm.imm = group(lex((root / "riscv/Const.scala").read_text()), "IMM")
        vm.env.update(sk=sk, Decode={"UOP": vm.m.port("instruction", 32)}, Global={"PC": vm.m.port("pc", 39)})
        vm.scope(group(logic, "src", "val"))
        vm.finish(work)
    vm = Sources("AddSub", Riscv={"XLEN": xlen}, sk=sk, splitedAddSub=False)
    vm.functions["this"] = lambda x: x
    vm.functions["has"] = lambda *ks: any(k in opkeys for k in ks)
    vm.env.update(
        ss={k: vm.m.port(k, 1) for k in ("REVERT", "ZERO", "UNSIGNED")},
        SRC1=vm.m.port("SRC1", xlen),
        SRC2=vm.m.port("SRC2", xlen),
        ADD_SUB=vm.m.port("sum", xlen, True),
        LESS=vm.m.port("less", 1, True),
    )
    vm.scope(group(logic, "addsub", "val"))
    vm.finish(work)
