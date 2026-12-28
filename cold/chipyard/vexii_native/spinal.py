"""An interpreter for a synthesizable Scala/SpinalHDL subset.

Lexical scopes, collections, higher-order operations, host conditionals and
hardware control flow are deliberately distinct. Only a selected constructor
and functions it calls are interpreted. An unhandled expression is an error.
"""

import re
from dataclasses import dataclass

from .logic import (
    Bits,
    Module,
    binary,
    cat,
    const,
    fold,
    inv,
    map_fields,
    mux,
    oh_to_uint,
    pack,
    select_one,
)


@dataclass
class Group:
    kind: str
    body: list


def lex(text):
    pattern = (
        r'//[^\n]*|/\*.*?\*/|(?:[UBS])?"(?:\\.|[^"\\])*"|'
        r"[a-zA-Z_$][\w$]*|0x[\da-fA-F]+|\d+|[!#%&*+\-/:<=>?@\\^|~]+|\n|\S"
    )
    stack = [Group("", [])]
    for m in re.finditer(pattern, text, re.DOTALL):
        t = m[0]
        if t.startswith(("//", "/*")):
            continue
        if t in ("(", "{", "["):
            stack.append(Group(t, []))
        elif t in (")", "}", "]"):
            group = stack.pop()
            if group.kind != {")": "(", "]": "[", "}": "{"}[t]:
                raise ValueError("Mismatched Scala delimiters")
            stack[-1].body.append(group)
        elif t != "\n" or stack[-1].kind in ("{", ""):
            stack[-1].body.append(t)
    if len(stack) != 1:
        raise ValueError("Open Scala scope")
    return stack[0].body


def split(xs, sep):
    start = 0
    for i, x in enumerate(xs):
        if x in sep:
            if i > start:
                yield xs[start:i]
            start = i + 1
    if len(xs) > start:
        yield xs[start:]


def group(xs, label, token="class"):
    for i in range(len(xs) - 1):
        if xs[i : i + 2] == [token, label]:
            return next(x.body for x in xs[i + 2 :] if isinstance(x, Group) and x.kind == "{")
    raise ValueError(f"No {token} {label}")


def log2(n):
    if n < 1:
        raise ValueError(f"log2Up({n})")
    return (n - 1).bit_length()


@dataclass
class Span:
    low: int
    high: int


@dataclass
class Indexed:
    items: list
    index: Bits


@dataclass
class Part:
    signal: Bits
    span: Span


class Memory:
    def __init__(self, m, name, shape, count):
        self.m = m
        self.name = name
        self.count = count
        self.shape = shape
        self.width = pack(shape).width
        self.ports = 0
        self.writes = []
        if count == 1:
            self.word = m.signal(name, self.width, True)
        else:
            m.decls[name] = f"val {name} = Mem({count}, U{self.width})"

    def port(self, mode, address):
        if self.count == 1:
            return self.word
        key = f"{self.name}_{mode}_{self.ports}"
        self.ports += 1
        self.m.emit(f"val {key} = memPort({self.name}, {mode}, {address}, clk)")
        return Bits(key, self.width)

    def write_port(self):
        keys = {"valid": Bits("", 1), "address": Bits("", log2(self.count)), "data": self.shape}
        w = map_fields(lambda b: self.m.signal(self.name + "_cmd", b.width), keys)
        self.writes.append(w)
        return w

    def finish(self):
        for w in self.writes:
            self.m.emit(f"when ({w['valid']}) {{")
            self.m.level += 1
            dst = self.port("write", w["address"])
            self.m.emit(f"{dst} := {pack(w['data'])}")
            self.m.level -= 1
            self.m.emit("}")

    def read(self, addr):
        data = self.port("read", addr)
        index = 0

        def unpack(field):
            nonlocal index
            index += field.width
            return data.slice(index - 1, index - field.width)

        return map_fields(unpack, self.shape)


class Scala:
    precedence = (
        (":=",),
        ("generate",),
        ("clearWhen", "setWhen", "init", "until", "to", "downto"),
        ("||", "|", "|<<"),
        ("^",),
        ("&&", "&"),
        ("===", "=/=", "==", "!="),
        ("<", ">", ">=", "<=", "<<", ">>"),
        ("+:", "->"),
        ("+", "-", "+^", "-^"),
        ("*", "/", "%"),
        ("##", "@@"),
    )

    def __init__(self, name, **env):
        self.m = Module(name)
        self.env = env
        self.env.update({"True": const(1), "False": const(0), "true": True, "false": False})
        self.prefix = ""
        self.name = ""
        self.switch = []
        self.memories = []
        self.functions = {}

    def signal(self, n, reg=False, init=None):
        return self.m.signal(self.prefix + self.name, n, reg, init)

    def member(self, obj, name, args):
        if name == "removeAssignments":
            return obj  # the subsequent assignment takes priority
        if name in ("resized", "asUInt", "allowUnsetRegToAvoidLatch"):
            return obj
        if name == "asBits":
            return pack(obj)
        if name == "toInt":
            return int(obj)
        if name in ("setWhen", "clearWhen", "init"):
            return self.op(name, obj, self.expr(args[0]))
        if name in ("andR", "orR"):
            x = pack(obj)
            return Bits(f"{name.lower()}({x})", 1)
        if name in ("size", "length") and not isinstance(obj, dict):
            return len(obj)
        if isinstance(obj, Memory):
            if name == "writePort":
                return obj.write_port()
            if name == "readAsync":
                return obj.read(self.expr(args[0]))
            if name == "readAsyncPort":
                addr = self.signal(log2(obj.count))
                return {"address": addr, "data": obj.read(addr)}
        if isinstance(obj, dict):
            if name == "assignSomeByName" or name == "weakAssignFrom":
                other = self.expr(args[0])
                for key, sig in obj.items():
                    if key in other:
                        self.m.assign(sig, other[key])
                    elif name == "weakAssignFrom":
                        self.m.assign(sig, 0)
                return obj
            if name == "arbitrationFrom":
                stream = self.expr(args[0])
                self.m.assign(obj["valid"], stream["valid"])
                self.m.assign(stream["ready"], obj["ready"])
                return obj
            if name == "fire":
                return binary("&&", obj["valid"], obj["ready"])
            if name == "translateWith":
                return dict(obj, payload=self.expr(args[0]))
            if name in obj:
                return obj[name]
            if isinstance(obj.get("payload"), dict) and name in obj["payload"]:
                return obj["payload"][name]
        if isinstance(obj, Bits):
            if name == "muxList":
                cases = self.expr(args[0])
                val = cases[-1][1]
                for key, data in reversed(cases[:-1]):
                    val = mux(binary("===", obj, key), data, val)
                return val
            if name == "orMask":
                return mux(self.expr(args[0]), const((1 << obj.width) - 1, obj.width), obj)
            if name == "resize":
                return obj.resize(self.expr(args[0]))
            if name == "msb":
                return obj.bit(obj.width - 1)
            if name == "takeHigh":
                return obj.slice(obj.width - 1, obj.width - self.expr(args[0]))
            if name == "dropLow":
                return obj.slice(obj.width - 1, self.expr(args[0]))
            if name == "subdivideIn":
                count = self.expr(args[0])
                n, extra = divmod(obj.width, count)
                if extra:
                    raise ValueError("Nonintegral subdivision")
                return [obj.slice(i + n - 1, i) for i in range(0, obj.width, n)]
        if isinstance(obj, (list, tuple, range)):
            if name == "zipWithIndex":
                return [(x, i) for i, x in enumerate(obj)]
            if name == "max":
                return max(obj)
            if name == "read":
                idx = self.expr(args[0])
                if isinstance(idx, int):
                    return obj[idx]
                result = obj[-1]
                for i in reversed(range(len(obj) - 1)):
                    result = mux(binary("===", idx, i), obj[i], result)
                return result
            if name == "last":
                return obj[-1]
            if name == "range":
                return range(len(obj))
            if name == "tail":
                return obj[1:]
            if name == "drop":
                return obj[self.expr(args[0]) :]
            if name == "take":
                return obj[: self.expr(args[0])]
            if name == "zipped":
                return list(zip(*obj, strict=True))
            if name in ("map", "foreach", "reduce", "filter"):
                body = args[0].copy()
                while body and body[0] == "\n":
                    body.pop(0)
                while body and body[-1] == "\n":
                    body.pop()
                if body[0] == "case":
                    body = body[1:]
                if name == "reduce":
                    if body[::2] != ["_", "_"]:
                        raise ValueError("Expected a binary reducer")
                    return fold(body[1], obj)
                res = []
                for item in obj:
                    if "=>" in body:
                        params = body[0]
                        bindings = (
                            dict(zip(params.body[::2], item, strict=True))
                            if isinstance(params, Group)
                            else {params: item}
                        )
                        if name == "foreach":
                            value = self.scope(body[2:], bindings=bindings)
                        else:
                            value = self.local_expr(body[2:], bindings)
                    else:
                        values = item if isinstance(item, tuple) else (item,)
                        keys = iter([f"arg{i}" for i in range(len(values))])
                        expr = [next(keys) if t == "_" else t for t in body]
                        value = self.local_expr(expr, {f"arg{i}": v for i, v in enumerate(values)})
                    if name != "filter":
                        res.append(value)
                    elif value:
                        res.append(item)
                return res
        raise ValueError(f"Unhandled member {name} on {type(obj).__name__}")

    def op(self, op, lhs, rhs):
        if op == "init":
            self.m.init(lhs, rhs)
        elif op in ("clearWhen", "setWhen"):
            self.m.assign(lhs, int(op == "setWhen"), rhs)
        elif op == ":=":
            if isinstance(lhs, Indexed):
                for i, value in enumerate(lhs.items):
                    self.m.assign(value, rhs, binary("===", lhs.index, i))
            elif isinstance(lhs, Part):
                x, r = lhs.signal, lhs.span
                prev = self.m.next_values[x]
                self.m.assign(
                    x,
                    cat(
                        prev.slice(x.width - 1, r.high + 1),
                        const(rhs, r.high - r.low + 1),
                        prev.slice(r.low - 1, 0),
                    ),
                )
            elif isinstance(rhs, tuple) and rhs[0] == "default":
                self.m.assign(lhs, cat(*([rhs[1]] * lhs.width)))
            else:
                self.m.assign(lhs, rhs)
        elif op == "->":
            return (lhs, rhs)
        elif op == "|<<" and isinstance(rhs, Bits):
            return Bits(f"bits(dshl({lhs}, {rhs}), {lhs.width - 1}, 0)", lhs.width)
        elif op == "until":
            return range(lhs, rhs)
        elif op == "downto":
            return Span(rhs, lhs)
        elif op == "to":
            return range(lhs, rhs + 1)
        elif op == "+:":
            return [lhs, *rhs]
        elif op == ">>" and isinstance(lhs, dict):
            self.op("<<", rhs, lhs)
        elif op == "<<" and isinstance(lhs, dict):
            self.m.assign(lhs["valid"], rhs["valid"])
            self.m.assign(lhs["payload"], rhs["payload"])
            self.m.assign(rhs["ready"], lhs["ready"])
        elif isinstance(lhs, int) and isinstance(rhs, int):
            return {
                "+": int.__add__,
                "-": int.__sub__,
                "*": int.__mul__,
                "/": int.__floordiv__,
                "&": int.__and__,
                "|": int.__or__,
                "%": int.__mod__,
                "==": int.__eq__,
                "!=": int.__ne__,
                ">": int.__gt__,
                "<": int.__lt__,
                ">=": int.__ge__,
                "<=": int.__le__,
                "&&": lambda a, b: a and b,
                "||": lambda a, b: a or b,
                "<<": int.__lshift__,
                ">>": int.__rshift__,
            }[op](lhs, rhs)
        else:
            return binary(op, lhs, rhs)
        return lhs

    def call(self, name, args):
        if name in self.functions:
            return self.functions[name](*args)
        if name in ("UInt", "Bits", "Bool"):
            return (
                self.signal(args[0] if args and name != "Bool" else 1)
                if name != "Bool" or not args
                else const(args[0])
            )
        if name == "Cat":
            return pack(args[0])
        if name == "Vec":
            if len(args) == 1:
                return args[0]
            return [args[0]] + [
                map_fields(lambda x: self.signal(x.width), args[0]) for _ in range(args[1] - 1)
            ]
        if name in ("Reg", "cloneOf", "CombInit", "RegInit", "RegNext", "RegNextWhen"):
            reg = name.startswith("Reg")
            init = name == "RegInit"
            dst = map_fields(lambda x: self.signal(x.width, reg, x if init else None), args[0])
            if name in ("RegNext", "CombInit", "RegNextWhen"):
                self.m.assign(dst, args[0], args[1] if len(args) > 1 else None)
            return dst
        if name == "Mem":
            args[0] = map_fields(lambda x: Bits("", x) if isinstance(x, int) else x, args[0])
            mem = Memory(self.m, self.prefix + self.name, *args)
            self.memories.append(mem)
            return mem
        if name == "Stream":
            return {"valid": self.signal(1), "ready": self.signal(1), "payload": args[0]}
        if name == "BigInt":
            return int(args[0])
        if name in ("U", "B") and len(args) == 2:
            return const(*args)
        if name in ("U", "B"):
            return pack(args[0]) if isinstance(args[0], (list, tuple)) else const(args[0])
        if name == "Mux":
            return mux(*args)
        if name == "MuxOH":
            return select_one(*args)
        if name == "OHToUInt":
            return oh_to_uint(*args)
        if name in ("OHMasking.first", "OHMasking.firstV2"):
            x = pack(args[0])
            val = binary("&", x, inv(binary("-", x, 1)))
            return val if isinstance(args[0], Bits) else [val.bit(i) for i in range(x.width)]
        if name == "OHMasking.roundRobin":
            req, pri = map(pack, args)
            both = cat(req, req)
            grant = binary("&", both, inv(binary("-", both, pri)))
            return [binary("|", grant.bit(i), grant.bit(i + req.width)) for i in range(req.width)]
        if name in ("assert", "require"):
            if args != [True]:
                raise ValueError(f"Unmet host requirement {args}")
            return
        if name == "widthOf":
            return pack(args[0]).width
        if name == "log2Up":
            return log2(*args)
        if name == "isPow2":
            return args[0] == 1 << log2(args[0])
        raise ValueError(f"Unsupported Scala call {name}")

    def local_expr(self, xs, bindings):
        old = self.env
        self.env = {**old, **bindings}
        try:
            return self.expr(xs)
        finally:
            self.env = old

    def expr(self, xs, target=False):
        if not xs:
            raise ValueError("Empty expression")
        if xs[:1] == ["default"] and xs[1] == "->":
            return ("default", self.expr(xs[2:]))
        if xs[0] == "for" and xs[2] == "yield":
            name, arrow, *bounds = xs[1].body
            if arrow != "<-":
                raise ValueError("Unsupported generator")
            return [self.local_expr(xs[3:], {name: i}) for i in self.expr(bounds)]
        if xs[0] == "if":
            otherwise = xs.index("else")
            return self.expr(xs[2:otherwise] if self.expr(xs[1].body) else xs[otherwise + 1 :])
        if xs[0] == "new" and xs[1] == "Area":
            return self.scope(xs[2].body, self.name)
        if len(xs) >= 3 and xs[-2] == "match":
            key = self.expr(xs[:-2])
            for case in split(xs[-1].body, ("case",)):
                case = [t for t in case if t != "\n"]
                if case and self.expr(case[:1]) == key:
                    return self.expr(case[2:])
            raise ValueError("Nonexhaustive Scala match")
        for ops in self.precedence:
            for i in range(len(xs) - 2, 0, -1):
                op = xs[i]
                if op not in ops or xs[i - 1] == ".":
                    continue
                lhs = self.expr(xs[:i], target=op == ":=")
                if op == "generate":
                    return self.expr(xs[i + 1 :]) if lhs else None
                return self.op(op, lhs, self.expr(xs[i + 1 :]))
        first = xs[0]
        if first in ("!", "~"):
            value = self.expr(xs[1:])
            return inv(value) if isinstance(value, Bits) else not value
        if len(xs) > 1 and xs[-1] in ("bits", "bit", "slices"):
            return self.expr(xs[:-1])
        xs = list(xs)
        item = xs.pop(0)
        if isinstance(item, Group):
            if item.kind == "{":
                return self.scope(item.body, self.name)
            items = [self.expr(p) for p in split(item.body, (",",))]
            v = items[0] if len(items) == 1 else tuple(items)
        elif item in self.env:
            v = self.env[item]
        elif item.isdigit():
            v = int(item)
        elif item.startswith('U"'):
            v = const(int(item[2:-1], 2), len(item) - 3)
        else:
            if item in ("Mem", "Vec") and xs[0] == "." and xs[1] == "fill":
                count = self.expr(xs[2].body)
                if item == "Mem":
                    return self.call("Mem", [self.expr(xs[3].body), count])
                return [self.expr(xs[3].body) for _ in range(count)]
            if item == "OHMasking" and xs[0] == ".":
                item += "." + xs[1]
                del xs[:2]
            if not xs or not isinstance(xs[0], Group):
                raise ValueError(f"Unknown Scala value {item}")
            v = self.call(item, [self.expr(a) for a in split(xs.pop(0).body, (",",))])
        while xs:
            t = xs.pop(0)
            if t == ".":
                method = xs.pop(0)
                args = []
                indexed = isinstance(v, dict) and (
                    method in v or (isinstance(v.get("payload"), dict) and method in v["payload"])
                )
                if xs and isinstance(xs[0], Group) and not indexed:
                    args = list(split(xs.pop(0).body, (",",)))
                v = self.member(v, method, args)
            elif isinstance(t, Group):
                args = [self.expr(a) for a in split(t.body, (",",))]
                if isinstance(v, Bits):
                    span = (
                        args[0]
                        if isinstance(args[0], Span)
                        else Span(args[0], args[0] + (args[1] if len(args) > 1 else 1) - 1)
                    )
                    v = Part(v, span) if target else v.slice(span.high, span.low)
                elif isinstance(v, list) and isinstance(args[0], Bits):
                    v = Indexed(v, args[0]) if target else self.member(v, "read", [t.body])
                else:
                    v = v[args[0]]
            else:
                raise ValueError(f"Unsupported Scala suffix {t}")
        return v

    def scope(self, body, name="", bindings=None):
        old, prefix, label = self.env, self.prefix, self.name
        self.env = {**old, **(bindings or {})}
        if name:
            self.prefix += name + "_"
        fields = {}
        try:
            for stmt in split(body, (";", "\n")):
                try:
                    fields.update(self.statement(stmt))
                except (ValueError, KeyError, IndexError, TypeError) as exc:
                    context = " ".join(x if isinstance(x, str) else x.kind + "…" for x in stmt)
                    raise ValueError(
                        f"{self.m.name} {self.prefix} while interpreting {context}: {exc}"
                    ) from exc
            return fields
        finally:
            self.env, self.prefix, self.name = old, prefix, label

    def statement(self, line):
        head = line[0]
        if head in ("def", "override"):
            return {}
        if head == "val":
            i = line.index("=")
            result = {}
            for name in line[1:i:2]:
                self.name = name
                if line[i + 1 : i + 3] == ["new", "Bundle"]:
                    value = self.bundle(line[-1].body, name)
                else:
                    value = self.expr(line[i + 1 :])
                result[name] = self.env[name] = value
            return result
        if head in ("assert", "require"):
            self.expr(line)
        elif head == "if":
            end = line.index("else") if "else" in line else len(line)
            if self.expr(line[1].body):
                self.statement(line[2:end])
            elif end < len(line):
                self.statement(line[end + 1 :])
        elif head == "for":
            key, arrow, *bounds = line[1].body
            if arrow != "<-":
                raise ValueError("Expected Scala generator")
            guard = bounds.index("if") if "if" in bounds else len(bounds)
            values = self.expr(bounds[:guard])
            if isinstance(values, Span):
                values = range(values.high, values.low - 1, -1)
            for value in values:
                bindings = (
                    dict(zip(key.body[::2], value, strict=True)) if isinstance(key, Group) else {key: value}
                )
                if guard == len(bounds) or self.local_expr(bounds[guard + 1 :], bindings):
                    self.scope(line[2:], bindings=bindings)
        elif head in ("when", "is", "switch"):
            key = self.expr(line[1].body)
            if head == "switch":
                self.switch.append(key)
                self.scope(line[2].body)
                self.switch.pop()
            else:
                if head == "is":
                    key = binary("===", self.switch[-1], key)
                self.m.emit(f"when ({key}) {{")
                self.m.level += 1
                self.scope(line[2].body)
                self.m.level -= 1
                self.m.emit("}")
        elif isinstance(head, Group) and head.kind == "{":
            self.scope(head.body)
        elif head == "class" or head == "import":
            pass  # Local type declaration or names provided by the outer scope.
        else:
            self.expr(line)
        return {}

    def finish(self, work):
        for mem in self.memories:
            mem.finish()
        self.m.finish(work)
