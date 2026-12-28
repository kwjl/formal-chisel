"""Elaborate Vexii's add / decode / addDecoding calls for integer units."""

import re

from .logic import Module, binary, const, fold, mux
from .spinal import Group, split


def layer_order(root):
    src = (root / "Param.scala").read_text()
    service = (root / "execute/Service.scala").read_text()
    if "getLayers().toSeq.sortBy(_.priority).indexOf(ll)" not in service:
        raise ValueError("Unsupported LaneLayer ordering")
    specs = re.findall(r'new LaneLayer\("(\w+)(\d)", lane(\d), priority = (-?\d+)\)', src)
    orders = set()
    for lane in ("0", "1"):
        order = sorted((int(prio), name) for name, i, j, prio in specs if i == j == lane)
        if len(order) != 2 or order[0][0] == order[1][0]:
            raise ValueError("Expected two integer layers per lane")
        orders.add(tuple(name for _, name in order))
    if len(orders) != 1:
        raise ValueError("Inconsistent layer orders")
    return orders.pop()


class Decoding:
    def __init__(self, root, options):
        self.patterns = {}
        for obj in ("Rvi", "RvZbx"):
            src = (root / f"riscv/{obj}.scala").read_text()
            for name, bits in re.findall(
                r'^\s*val\s+(\w+)\s*=\s*Type\w+\(M"([-01]{32})"\)', src, re.MULTILINE
            ):
                self.patterns[obj + "." + name] = [bits]
        self.ori = "Rvi.ORI_FULL"
        if "lsu-software-prefetch" in options:
            rvi = (root / "riscv/Rvi.scala").read_text()
            body = rvi.split("def ORI(", 1)[1].split("}", 1)[0]
            self.ori = "Rvi.ORI"
            self.patterns[self.ori] = re.findall(r'M"([-01]{32})"', body)
        self.layers = layer_order(root)
        self.keys = {"SRC1": [], "SRC2": [], "Op": []}
        self.rows = {}
        self.fields = {}

    def register(self, vm, plugin, body, env):
        unit = plugin.removesuffix("Plugin")
        local = {"abce": env.get("AluBitwiseCtrlEnum")}
        for field, value in env.items():
            key = unit + "_" + field
            if field != "SEL" and key in vm.m.ports:
                self.fields[key] = value.width

        def opcode(xs):
            if len(xs) == 1 and isinstance(xs[0], Group):
                return opcode(xs[0].body)
            if xs[0] == "if":
                idx = xs.index("else")
                return opcode(xs[2:idx] if vm.expr(xs[1].body) else xs[idx + 1 :])
            if len(xs) == 1 and xs[0] in local:
                return local[xs[0]]
            ref = "".join(xs)
            if ref not in self.patterns:
                raise ValueError(f"Unknown micro-op {ref}")
            return ref

        def register_lines(lines):
            for stmt in split(lines, ("\n", ";")):
                if stmt[0] == "if":
                    if vm.expr(stmt[1].body):
                        register_lines(
                            stmt[2].body if len(stmt) == 3 and isinstance(stmt[2], Group) else stmt[2:]
                        )
                elif stmt[0] == "for":
                    if "addDecoding" in str(stmt):
                        var, arrow, seq, items = stmt[1].body
                        if (arrow, seq) != ("<-", "List"):
                            raise ValueError("Unsupported layer iterator")
                        for item in split(items.body, (",",)):
                            local[var] = opcode(item)
                            register_lines(stmt[2].body)
                        del local[var]
                elif stmt[:2] == ["val", "ORI"]:
                    local["ORI"] = self.ori
                elif stmt[:2] == ["val", "zeroExtend"]:
                    local[stmt[1]] = opcode(stmt[3:])
                elif stmt[0] in ("add", "layer"):
                    ref = opcode(stmt[1].body)
                    if stmt[0] == "add":
                        for src in split(stmt[stmt.index("srcs") + 1].body, (",",)):
                            category, dot, k = src
                            keys = self.keys[category]
                            if k not in keys:
                                keys.append(k)
                        if ref in self.rows:
                            raise ValueError("Multiple registrations for " + ref)
                        self.rows[ref] = (unit, {})
                    target, assignments = self.rows[ref]
                    if target != unit:
                        raise ValueError("Decode targets different unit")
                    if stmt[-2] not in ("decode", "addDecoding"):
                        if stmt[-2] != "srcs":
                            raise ValueError("Unknown decode call")
                        continue
                    for arg in split(stmt[-1].body, (",",)):
                        field, arrow, *expr = arg
                        key = unit + "_" + field
                        if arrow != "->" or key not in self.fields or key in assignments:
                            raise ValueError("Bad decode assignment " + key)
                        assignments[key] = const(vm.local_expr(expr, local), self.fields[key])

        register_lines(body[: body.index("uopRetainer")])

    def emit(self, work):
        m = Module("IntegerDecode")
        uop = m.port("instruction", 32)
        layer = m.port("layer", 1)
        rows = []
        units = {}
        certificate = []
        for ref, (unit, fields) in self.rows.items():
            matches = []
            for bits in self.patterns[ref]:
                mask = int("".join("0" if b == "-" else "1" for b in bits), 2)
                data = int(bits.replace("-", "0"), 2)
                if any(
                    name != ref and (data ^ other) & mask & care == 0 for name, care, other in certificate
                ):
                    raise ValueError("Overlapping integer opcode " + ref)
                certificate.append((ref, mask, data))
                matches.append(binary("===", binary("&", uop, mask), data))
            hit = m.signal("hit_" + ref.split(".")[1], 1)
            m.assign(hit, fold("||", matches))
            units.setdefault(unit, []).append(hit)
            rows.append((hit, fields))
        for unit, hits in units.items():
            match = fold("||", hits)
            for i, name in enumerate(self.layers):
                m.assign(
                    m.port(name + "_" + unit + "_SEL", 1, True), binary("&&", binary("===", layer, i), match)
                )
        for key, width in self.fields.items():
            cases = [mux(hit, fields[key], const(0, width)) for hit, fields in rows if key in fields]
            if not cases:
                raise ValueError("Missing decode for " + key)
            m.assign(m.port(key, width, True), fold("|", cases))
        m.finish(work)
        return certificate


def proof(root, rows):
    if not rows:
        raise ValueError("Empty opcode table")
    ids = {}
    entries = []
    for name, mask, value in rows:
        idx = ids.setdefault(name, len(ids))
        entries.append(f"({idx}, {mask}, {value})")
    checker = (root / "formal/Decode.lean").read_text().removeprefix("import Std")
    return (
        checker
        + f"""
def integerRows : List IntegerDecode.Row :=
  [{", ".join(entries)}]

theorem integer_realizable : IntegerDecode.Realizable integerRows :=
  IntegerDecode.realizable (by decide)

theorem integer_unambiguous : IntegerDecode.Unambiguous integerRows :=
  IntegerDecode.checked (by decide)
"""
    )
