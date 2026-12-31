"""Lossless row packing for the normalized two-state CIRCT source graph.

Keep operands in CIRCT order. In particular, only the Lean compiler
chooses how to implement greater-than comparisons. Several CIRCT names
represent the same two-state, binary operation in this IR.
"""

from decimal import Decimal

from fabric_certificate import pages, tree

TAGS = {
    name: index
    for index, name in enumerate(
        (
            "hw.constant",
            "comb.and",
            "comb.or",
            "comb.xor",
            "comb.add",
            "comb.sub",
            "comb.mul",
            "comb.shl",
            "comb.shru",
            "comb.shrs",
            "comb.concat",
            "comb.mux",
            "comb.extract",
            "comb.replicate",
            "comb.icmp.eq",
            "comb.icmp.ne",
            "comb.icmp.ult",
            "comb.icmp.ule",
            "comb.icmp.slt",
            "comb.icmp.sle",
            "comb.parity",
            "hw.array_get",
            "hw.array_inject",
            "hw.bitcast",
            "comb.icmp.ugt",
            "comb.icmp.uge",
            "comb.icmp.sgt",
            "comb.icmp.sge",
        )
    )
}
for alias, standard in (
    ("hw.aggregate_constant", "hw.constant"),
    ("hw.array_create", "comb.concat"),
    ("hw.array_concat", "comb.concat"),
    ("seq.reset", "comb.mux"),
    ("seq.enable", "comb.mux"),
    ("comb.icmp.ceq", "comb.icmp.eq"),
    ("comb.icmp.cne", "comb.icmp.ne"),
):
    TAGS[alias] = TAGS[standard]


def raw(sig, data, count):
    widths = [w for _, w in sig["inputs"] + sig["state"]]
    rows = [0] * len(widths)
    constants = []
    text, outputs = data.decode("ascii").split("outputs\n")
    ids = [int(j) for j in outputs.split()]
    if len(ids) != len(sig["outputs"]) + len(sig["state"]) or text.count("\n") != count:
        raise ValueError("incomplete CIRCT SSA graph")
    for line in text.splitlines():
        op, size, x, y, z = line.split()
        if op not in TAGS or not all(i.isdecimal() for i in (size, x, y, z)):
            raise ValueError("invalid CIRCT SSA instruction")
        k, a, b, c = TAGS[op], int(Decimal(x)), int(y), int(z)
        widths.append(int(size))
        if k == 0 and a >= 1 << 17:
            constants.append((len(rows), a))
            k, a = 31, 0
        if max(a, b, c) >= 1 << 17:
            raise ValueError("CIRCT SSA operand overflow")
        rows.append((k << 51) | (a << 34) | (b << 17) | c)
    return f"⟨{pages(rows, 56)},\n{pages(widths, 19)},\n{tree(constants or [(0, 0)])},\n{pages(ids, 17)}⟩"
