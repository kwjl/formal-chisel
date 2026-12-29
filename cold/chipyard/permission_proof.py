"""Check named connections in the parent BoomTile outside the typed views."""

import re

from fabric_proof import one


def module(sv, name):
    key = "\nmodule " + name + "("
    if sv.count(key) != 1:
        raise ValueError(f"expected one {name} in BoomTile.sv")
    start = sv.index(key) + len(key)
    return (
        re.sub(r"//[^\n]*", "", sv[start : sv.index("endmodule", start)])
        .split(");", 1)[1]
        .strip()
    )


def pins(body, kind, name):
    text = one(r"^  " + kind + r"\s+" + name + r"\s*\(([^;]*)\);", "\n  " + body)
    pairs = re.findall(r"\.(\w+)\s*\((.*?)\)\s*(?:,|$)", text, re.DOTALL)
    if len(pairs) != len(dict(pairs)):
        raise ValueError(f"duplicate connection on {kind} {name}")
    return dict(pairs)


def check(actual, expected):
    for port, expr in expected.items():
        if actual.get(port) != expr:
            raise ValueError(f"expected .{port}({expr}), got {actual.get(port)}")
