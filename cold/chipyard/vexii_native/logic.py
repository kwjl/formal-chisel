"""Typed lowering primitives for native Scala/Spinal elaboration.

Values are unsigned bit vectors, record fields or Scala collections. The
compiler emits native Chisel expressions and preserves source update order.
"""

from dataclasses import dataclass
from functools import reduce


@dataclass(frozen=True)
class Bits:
    code: str
    width: int

    def __str__(self):
        return self.code

    def resize(self, n):
        if self.width == n:
            return self
        if n < self.width:
            return self.slice(n - 1, 0)
        if not self.width:
            return const(0, n)
        return Bits(f"pad({self}, {n})", n)

    def slice(self, hi, lo):
        if hi == lo - 1:
            return Bits("", 0)
        if not 0 <= lo <= hi < self.width:
            raise ValueError(f"Bad slice {self}({hi} downto {lo})")
        if lo == 0 and hi + 1 == self.width:
            return self
        return Bits(f"bits({self}, {hi}, {lo})", hi - lo + 1)

    def bit(self, i):
        return self.slice(i, i)


def const(v, n=None):
    if isinstance(v, Bits):
        return v if n is None else v.resize(n)
    if not isinstance(v, int) or v < 0:
        raise ValueError(f"Expected unsigned integer, got {v}")
    n = max(1, v.bit_length()) if n is None else n
    if v.bit_length() > n:
        raise ValueError(f"Literal {v} overflows U{n}")
    return Bits(f"{int(v)}.U({n}.W)", n)


def cat(*xs):
    xs = [const(x) for x in xs if not isinstance(x, Bits) or x.width]
    if not xs:
        return Bits("", 0)
    if len(xs) == 1:
        return xs[0]
    mid = len(xs) // 2
    return Bits(f"cat({cat(*xs[:mid])}, {cat(*xs[mid:])})", sum(x.width for x in xs))


def leaves(obj, prefix=""):
    if isinstance(obj, (list, dict, tuple)):
        for key, val in obj.items() if isinstance(obj, dict) else enumerate(obj):
            yield from leaves(val, f"{prefix}_{key}")
    else:
        yield prefix, obj


def map_fields(f, *objs):
    x = objs[0]
    if isinstance(x, dict):
        return {k: map_fields(f, *(v[k] for v in objs)) for k in x}
    if isinstance(x, (tuple, list)):
        return [map_fields(f, *row) for row in zip(*objs, strict=True)]
    return f(*objs)


def pack(x):
    return cat(*[v for _, v in leaves(x)][::-1])


def inv(x):
    return Bits(f"not({x})", x.width)


def binary(op, l, r):
    if op in ("##", "@@"):
        return cat(l, r)
    if op in ("<<", "|<<", ">>") and isinstance(r, int):
        if not r:
            return l
        if op == ">>":
            return l.slice(l.width - 1, r)
        v = Bits(f"shl({l}, {r})", l.width + r)
        return v.resize(l.width) if op == "|<<" else v
    l, r = const(l), const(r)
    n = max(l.width, r.width)
    tag = {
        "&": "and",
        "|": "or",
        "^": "xor",
        "&&": "and",
        "||": "or",
        "+": "add",
        "-": "sub",
        "+^": "add",
        "-^": "sub",
        "*": "mul",
        "===": "eq",
        "=/=": "neq",
        ">": "gt",
        "<": "lt",
        "<=": "leq",
        ">=": "geq",
    }[op]
    if op in ("&&", "||") and n != 1:
        raise ValueError("Expected boolean operands")
    if tag == "mul":
        return Bits(f"mul({l}, {r})", l.width + r.width)
    code = f"{tag}({l.resize(n)}, {r.resize(n)})"
    if tag in ("add", "sub"):
        v = Bits(code, n + 1)
        return v if op.endswith("^") else v.resize(n)
    return Bits(code, 1 if tag in ("eq", "neq", "lt", "gt", "leq", "geq") else n)


def mux(c, x, y):
    def select(a, b):
        a, b = const(a), const(b)
        n = max(a.width, b.width)
        return Bits(f"mux({c}, {a.resize(n)}, {b.resize(n)})", n)

    return map_fields(select, x, y)


def fold(op, xs):
    return reduce(lambda l, r: binary(op, l, r), xs)


def oh_to_uint(mask):
    bits = []
    for i in range((mask.width - 1).bit_length()):
        bits.append(fold("|", [mask.bit(j) for j in range(mask.width) if j & (1 << i)]))
    return cat(*bits[::-1])


def select_one(mask, xs):
    if len(mask) != len(xs):
        raise ValueError("Mismatched one-hot selection")
    if len(mask) == 1:
        return xs[0]
    if len(mask) == 2:
        return mux(mask[0], *xs)
    return map_fields(lambda *vs: fold("|", [mux(m, x, const(0, x.width)) for m, x in zip(mask, vs)]), *xs)


class Module:
    def __init__(self, name):
        self.name = name
        self.ports = {"clk": "input clk: Clock", "reset": "input reset: U1"}
        self.decls = {}
        self.body = []
        self.level = 0
        self.next_values = {}

    def emit(self, s):
        self.body.append("  " * self.level + s)

    def port(self, name, width, output=False):
        if not width:
            return Bits("", 0)
        if name in self.ports:
            raise ValueError(f"Duplicate port {name}")
        self.ports[name] = f"{'output' if output else 'input'} {name}: U{width}"
        return Bits(name, width)

    def stream(self, name, payload, master):
        return {
            "valid": self.port(name + "_valid", 1, master),
            "ready": self.port(name + "_ready", 1, not master),
            "payload": {k: self.port(name + "_payload_" + k, n, master) for k, n in payload.items()},
        }

    def signal(self, name, width, reg=False, init=None):
        if not width:
            return Bits("", 0)
        key = name
        suffix = 0
        while key in self.ports or key in self.decls:
            suffix += 1
            key = f"{name}_{suffix}"
        ref = Bits(key, width)
        self.decls[key] = f"val {key} = " + (f"Reg(U{width}, clk)" if reg else f"Wire(U{width})")
        if init is not None:
            self.init(ref, init)
        return ref

    def init(self, dst, value):
        if not dst.width:
            return
        name = dst.code
        if "= Reg(" not in self.decls[name]:
            raise ValueError(f"Cannot initialize {name}")
        init = const(value, dst.width)
        self.decls[name] = f"val {name} = RegInit(U{dst.width}, clk, asAsyncReset(reset), {init})"

    def assign(self, dst, src, enable=None):
        if isinstance(dst, (list, tuple, dict)):
            map_fields(lambda a, b: self.assign(a, b, enable), dst, src)
            return
        if not dst.width:
            return
        if dst.code not in self.decls and dst.code not in self.ports and "." not in dst.code:
            raise ValueError(f"Cannot assign {dst}")
        data = const(src).resize(dst.width)
        if enable is not None:
            self.emit(f"when ({enable}) {{")
            self.level += 1
        self.emit(f"{dst} := {data}")
        if enable is not None:
            self.level -= 1
            self.emit("}")
        if self.level:
            # A partial write may use the preceding full-width update.
            self.next_values[dst] = data

    def instance(self, name, component):
        self.decls[name] = f"val {name} = Module({component})"
        self.emit(f"{name}.clk := clk")
        self.emit(f"{name}.reset := reset")

    def finish(self, dest):
        src = [
            f"class {self.name} as {self.name} {{",
            *self.ports.values(),
            *self.decls.values(),
            *(f"{k} := DontCare" for k, v in self.decls.items() if "= Wire(" in v),
            *self.body,
        ]
        (dest / (self.name + ".nch")).write_text("\n  ".join(src) + "\n}\n")
