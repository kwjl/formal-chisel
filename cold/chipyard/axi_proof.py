"""Translate NativeMemory and NativeResponses to two-state Lean transition systems.

This intentionally small SystemVerilog reader accepts the unsigned combinational
expressions, unpacked RAMs, priority encoder and single posedge process used by
these two primitives. It consumes the complete modules. Unsupported syntax,
implicit truncation, extra processes and mismatched indices fail closed.
"""

import json
import re
from pathlib import Path

FORMAL = Path(__file__).resolve().parents[2] / "formal"
TOKENS = re.compile(r"//[^\n]*|\s+|(?:\d+'b[01]+|'[01])|\w+|<=|==|!=|&&|\|\||.")
PRECEDENCE = {"||": 1, "&&": 2, "|": 3, "&": 4, "==": 5, "!=": 5, "+": 6, "-": 6}


# Every input and output must match the generated wrapper. Store port
# widths here because the RTL interpreter also supports internal variables.
PORTS = {
    "NativeMemory": {
        "input": {
            1: "clock reset io_valid io_resp_ready io_aw_ready io_w_ready io_b_valid io_ar_ready io_r_valid io_r_bits_last",
            2: "io_b_bits_resp io_r_bits_resp",
            4: "io_tag io_b_bits_id io_r_bits_id",
            16: "io_wmask",
            32: "io_address",
            64: "io_r_bits_data",
            128: "io_wdata",
        },
        "output": {
            1: "io_ready io_resp_valid io_resp_error fault io_aw_valid io_w_valid io_w_bits_last io_b_ready io_ar_valid io_r_ready",
            4: "io_resp_tag io_aw_bits_id io_ar_bits_id",
            8: "io_w_bits_strb",
            32: "io_ar_bits_addr io_aw_bits_addr",
            64: "io_w_bits_data",
            128: "io_resp_data",
        },
    },
    "NativeResponses": {
        "input": {
            1: "clock reset valid ready error mem_valid mem_resp_valid mem_resp_error",
            4: "tag mem_resp_tag",
            16: "wmask",
            32: "address",
            128: "rdata mem_resp_data",
        },
        "output": {
            1: "mem_resp_ready refill_valid pause resp_valid resp_error",
            4: "resp_tag",
            32: "refill_address",
            128: "resp_data",
        },
    },
}


def kind(width, count=0):
    typ = "Bool" if width == 1 else f"BitVec {width}"
    return f"BitVec {count.bit_length() - 1} → {typ}" if count else typ


def literal(number, width):
    if not 1 <= width <= 128 or not 0 <= number < 1 << width:
        raise ValueError("AXI proof literal out of range")
    if width == 1:
        return "true" if number else "false"
    return f"{number}#{width}"


class RTL:
    def __init__(self, sv, module, depth):
        self.tokens = [t for t in TOKENS.findall(sv) if not t.isspace() and not t.startswith("//")][::-1]
        self.ptr = depth.bit_length() - 1
        self.depth = depth
        self.values = {"DEPTH": depth, "PTR": self.ptr}
        self.nets, self.wires, self.updates = {}, {}, {}
        self.take("module " + module)
        if module == "NativeMemory":
            # The top overrides the parameter. The generated certificate uses
            # the linked instance depth, independently checked in native_system.
            self.take("# ( parameter integer DEPTH =")
            int(self.pop())
            self.take(")")
        ports = {
            name: (direction, width)
            for direction, groups in PORTS[module].items()
            for width, names in groups.items()
            for name in names.split()
        }
        self.take("(")
        while True:
            direction, storage = self.pop(), self.pop()
            if (direction, storage) not in (("input", "wire"), ("output", "reg"), ("output", "wire")):
                raise ValueError("AXI proof unsupported port")
            width, name = self.width(), self.pop()
            if ports.pop(name, None) != (direction, width):
                raise ValueError(f"AXI proof unexpected port {name}")
            self.declare(name, "input" if direction == "input" else storage, width)
            if not self.eat(","):
                break
        self.take(") ;")
        if ports:
            raise ValueError(f"AXI proof missing ports {sorted(ports)}")
        if module == "NativeMemory":
            self.take("localparam integer PTR = $ clog2 ( DEPTH ) ;")
            self.encoder()
        while self.tokens and self.tokens[-1] != "always":
            if self.eat("assign"):
                self.assign(self.pop())
                continue
            storage = self.pop()
            if storage not in ("reg", "wire"):
                raise ValueError("AXI proof expected declaration")
            width = self.width()
            while True:
                name = self.pop()
                count = 0
                if self.eat("["):
                    self.take("0 :")
                    count = self.number() + 1
                    self.take("]")
                self.declare(name, storage, width, count)
                if storage == "wire":
                    self.assign(name)
                    break
                if not self.eat(","):
                    self.take(";")
                    break
        self.take("always @ ( posedge clock )")
        self.statement([])
        self.take("endmodule")
        if self.tokens:
            raise ValueError("AXI proof trailing module text")
        for name, (storage, _, _) in self.nets.items():
            if (storage == "wire" and name not in self.wires) or (
                storage == "reg" and not self.updates[name]
            ):
                raise ValueError(f"AXI proof undriven signal {name}")

    def pop(self):
        if not self.tokens:
            raise ValueError("AXI proof unexpected end of module")
        return self.tokens.pop()

    def eat(self, token):
        if self.tokens and self.tokens[-1] == token:
            self.pop()
            return True
        return False

    def take(self, pattern):
        for token in pattern.split():
            if not self.eat(token):
                raise ValueError(f"AXI proof expected {token}")

    def number(self):
        tok = self.pop()
        n = self.values[tok] if tok in self.values else int(tok)
        return n - int(self.pop()) if self.eat("-") else n

    def width(self):
        if not self.eat("["):
            return 1
        width = self.number() + 1
        self.take(": 0 ]")
        return width

    def declare(self, name, storage, width, count=0):
        if (
            name in self.nets
            or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name)
            or not 1 <= width <= 128
            or not 0 <= count <= 16
            or count & (count - 1)
        ):
            raise ValueError("AXI proof invalid declaration")
        self.nets[name] = storage, width, count
        if storage == "reg":
            self.updates[name] = []

    def encoder(self):
        # Unroll the blocking assignments in the only supported static loop.
        self.take("function automatic [ PTR - 1 : 0 ] index_of ( input [ DEPTH - 1 : 0 ] onehot ) ;")
        self.take("integer i ; begin index_of =")
        body = literal(self.number() if not self.eat("'0") else 0, self.ptr)
        self.take("; for ( i =")
        start = self.number()
        self.take("; i <")
        limit = self.number()
        self.take("; i = i + 1 ) if (")
        invert = self.eat("!")
        self.take("onehot [ i ] ) index_of = PTR ' ( i ) ; end endfunction")
        if not 0 <= start <= limit <= self.depth:
            raise ValueError("AXI proof invalid encoder bounds")
        for j in range(start, limit):
            body = f"if {'!' if invert else ''}onehot.getLsbD {j} then {j}#{self.ptr} else {body}"
        self.index_of = body

    def signal(self, name):
        if name not in self.nets:
            raise ValueError(f"AXI proof unknown signal {name}")
        storage, width, count = self.nets[name]
        if storage == "input":
            expr = f"i.{name}"
        elif storage == "reg":
            expr = f"s.{name}"
        elif name in self.wires:
            expr = f"({name} s i)"
        else:
            raise ValueError(f"AXI proof unsupported combinational dependency {name}")
        if count:
            self.take("[")
            j = self.index(count)
            expr = f"({expr} {j})"
        if self.eat("["):
            if self.tokens[-1] in self.values or self.tokens[-1].isdigit():
                high = low = self.number()
                if self.eat(":"):
                    low = self.number()
                self.take("]")
                if not 0 <= low <= high < width:
                    raise ValueError("AXI proof invalid slice")
                if low == high:
                    return f"({expr}.getLsbD {low})", 1
                return f"({expr}.extractLsb' {low} {high + 1 - low})", high + 1 - low
            j = self.index(width)
            return f"(testBit {expr} {j})", 1
        return expr, width

    def index(self, length):
        if length & (length - 1):
            raise ValueError("AXI proof non-power-of-two index")
        idx = self.require(length.bit_length() - 1)
        self.take("]")
        return idx

    def require(self, width):
        expr, actual = self.expression()
        if actual != width:
            raise ValueError(f"AXI proof expected {width} bits at {expr}, got {actual}")
        return expr

    def atom(self):
        tok = self.pop()
        if tok == "(":
            e = self.expression()
            self.take(")")
            return e
        if tok in ("!", "~", "-", "|"):
            x, w = self.atom()
            if tok == "!" and w == 1:
                return f"(!{x})", w
            if tok == "|" and w > 1:
                return f"({x} != 0#{w})", 1
            if tok in ("~", "-") and w > 1:
                return f"({'~~~' if tok == '~' else '-'}{x})", w
            raise ValueError("AXI proof unsupported unary expression")
        if tok == "{":
            a, wa = self.expression()
            self.take(",")
            b, wb = self.expression()
            self.take("}")
            if min(wa, wb) == 1:
                raise ValueError("AXI proof unsupported concatenation")
            return f"({a} ++ {b})", wa + wb
        if tok == "index_of":
            self.take("(")
            x = self.require(self.depth)
            self.take(")")
            return f"(index_of {x})", self.ptr
        if tok.isdigit():
            self.take("' (")
            x, w = self.expression()
            self.take(")")
            if w == 1 or int(tok) < w:
                raise ValueError("AXI proof unsupported cast")
            return f"({x}.setWidth {tok})", int(tok)
        if "'b" in tok:
            w, value = tok.split("'b")
            return literal(int(value, 2), int(w)), int(w)
        return self.signal(tok)

    def expression(self, priority=0):
        lhs, width = self.atom()
        while self.tokens and PRECEDENCE.get(self.tokens[-1], -1) >= priority:
            op = self.pop()
            if op in ("+", "-") and self.tokens[-1] == "1'b1" and width > 1:
                self.pop()
                rhs, w = f"1#{width}", width
            else:
                rhs, w = self.expression(PRECEDENCE[op] + 1)
            if width != w or (op in ("&&", "||")) != (width == 1) and op not in ("==", "!="):
                raise ValueError("AXI proof mixed widths or types")
            if op in ("==", "!="):
                width = 1
            if op in ("&", "|"):
                op *= 3
            lhs = f"({lhs} {op} {rhs})"
        if priority == 0 and self.eat("?"):
            if width != 1:
                raise ValueError("AXI proof conditional must have one-bit guard")
            a, width = self.expression()
            self.take(":")
            b = self.require(width)
            lhs = f"(if {lhs} then {a} else {b})"
        return lhs, width

    def assign(self, name):
        if self.nets.get(name, ("",))[0] != "wire" or name in self.wires:
            raise ValueError("AXI proof unexpected continuous assignment")
        self.take("=")
        self.wires[name] = self.require(self.nets[name][1])
        self.take(";")

    def statement(self, guards):
        if self.eat("begin"):
            while not self.eat("end"):
                self.statement(guards)
            return
        if self.eat("if"):
            self.take("(")
            cond = self.require(1)
            self.take(")")
            self.statement([*guards, cond])
            if self.eat("else"):
                self.statement([*guards, f"(!{cond})"])
            return
        name = self.pop()
        if name not in self.updates:
            raise ValueError(f"AXI proof unsupported clocked assignment {name}")
        _, width, count = self.nets[name]
        index = None
        if self.eat("["):
            index = self.index(count or width)
            if not count:
                width = 1
        elif count:
            raise ValueError("AXI proof whole-RAM assignment")
        self.take("<=")
        if self.eat("'0"):
            value = literal(0, width)
        elif self.eat("'1"):
            value = literal((1 << width) - 1, width)
        elif self.tokens[-1].isdigit() and self.tokens[-2] == ";":
            value = literal(int(self.pop()), width)
        else:
            value = self.require(width)
        self.take(";")
        self.updates[name].append((" && ".join(guards) or "true", index, value))

    def lean(self):
        pieces = []
        if hasattr(self, "index_of"):
            pieces.append(
                f"def index_of (onehot : BitVec {self.depth}) : BitVec {self.ptr} :=\n  {self.index_of}"
            )
        for storage, record in (("input", "Inputs"), ("reg", "State")):
            lines = [f"structure {record} where"]
            for name, (field, width, count) in self.nets.items():
                if field == storage:
                    lines.append(f"  {name} : {kind(width, count)}")
            pieces.append("\n".join(lines))
        for name, body in self.wires.items():
            # Keep a uniform interface for combinational outputs.
            s = "s" if re.search(r"\bs\b", body) else "_s"
            i = "i" if re.search(r"\bi\b", body) else "_i"
            pieces.append(
                f"def {name} ({s} : State) ({i} : Inputs) : {kind(self.nets[name][1])} :=\n  {body}"
            )
        # Nonblocking RHSs all read the old state. Only writes to the same
        # destination are composed, in source order, last enabled write wins.
        lines = ["def step (s : State) (i : Inputs) : State where"]
        projections = []
        for name, updates in self.updates.items():
            field = f"s.{name}"
            for guard, index, value in updates:
                if index is None:
                    field = f"(if {guard} then {value} else {field})"
                else:
                    write = "putMem" if self.nets[name][2] else "putBit"
                    field = f"({write} {field} ({guard}) {index} {value})"
            lines.append(f"  {name} := {field}")
            # Rewrite a register without expanding all the unrelated next-state
            # logic on each use. Lean checks each projection by reduction.
            projections.append(
                f"theorem step_{name} (s : State) (i : Inputs) :\n"
                f"    (step s i).{name} = {field} := rfl"
            )
        pieces.append("\n".join(lines))
        pieces.extend(projections)
        return "\n\n".join(pieces)


def certificate(out):
    depth = json.loads((out / "fabric.json").read_text())["transactions"]
    if depth not in (4, 8, 16):
        raise ValueError("Unsupported AXI memory proof depth")
    template = (FORMAL / "AXI.lean.in").read_text()
    for name in ("NativeMemory", "NativeResponses"):
        rtl = RTL((out / (name + ".sv")).read_text(), name, depth)
        template = template.replace("@" + name + "@", rtl.lean())
    return (
        template.replace("@depth@", str(depth))
        .replace("@ptr@", str(depth.bit_length() - 1))
        .replace("@cursor@", str(depth.bit_length()))
    )
