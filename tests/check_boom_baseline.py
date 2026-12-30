"""Reproduce the historical 546-read interface from two split RTL exports."""

import argparse
import hashlib
import json
from pathlib import Path

from native_hw import hw_equiv
import boom_equiv
import boom_upstream
from state_layout import plan


def baseline(a, hw, b, firrtl, digest):
    native = boom_equiv.Transition(a, hw, "hw")
    ref = boom_equiv.Transition(b, firrtl, "firrtl")
    mapping = plan(a, b)
    _, support = boom_equiv.miter(native, ref, mapping, [n for n, _ in b["outputs"]])
    layout = []
    boom_equiv._successor(native, ref, mapping, support, layout=layout)
    widths = dict(a["state"])
    fields = sorted((n, widths[n]) for n in boom_upstream._sources(layout))
    removed = [(n, w) for n, w in fields if n not in ref.results]
    names = [n for n, _ in removed]
    coords, _ = boom_upstream._coordinates([(names, [])], widths, "q")
    terms, roots, pins = native.cone(names)
    symbols = {}
    for key, pin in pins.items():
        if pin == ("inputs", "reset", 1):
            symbols[key] = "rst"
        elif pin[0] == "state" and pin[1] in coords:
            symbols[key] = coords[pin[1]]
        else:
            raise ValueError(f"unexpected retired CSR input {pin}")

    def translate(expr):
        return boom_equiv._VAR.sub(lambda m: symbols.get(m[0], m[0]), expr)

    return {"revision": "f2ea2cc", "count": len(fields),
            "sha256": hashlib.sha256(json.dumps(fields, separators=(",", ":")).encode()).hexdigest(),
            "removed": removed, "former_hw_sha256": digest,
            "lets": [f"let {key} := {translate(expr)}" for key, expr in terms],
            "updates": [translate(expr) for expr in roots]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("old_hw", type=Path)
    parser.add_argument("firrtl", type=Path)
    args = parser.parse_args()
    a, hw, digest = hw_equiv._translate(args.old_hw, "BoomTile", "hw", layout=True)
    b, firrtl, _ = hw_equiv._translate(args.firrtl, "BoomTile", "firrtl", layout=True)
    record = baseline(a, hw, b, firrtl, digest)
    path = Path(__file__).resolve().parents[1] / "formal/BoomUpstream.json"
    if json.dumps(record, indent=2) + "\n" != path.read_text():
        raise SystemExit("historical BOOM read set or retired update equations changed")
    print("PASS reproduced BOOM upstream fields and retired transition from split RTL")
