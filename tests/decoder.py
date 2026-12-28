#!/usr/bin/env python3
"""Prove that the minimized BOOM and Rocket decode tables respect all cared-for bits."""

import argparse
import re
import subprocess
from pathlib import Path


def export(data):
    tables = []
    for line in data.splitlines():
        op, pattern, *values = line.split()
        if op == "table" and not values and re.fullmatch("[01?]+", pattern):
            tables.append((pattern, [], []))
            continue
        if not tables or not re.fullmatch(r"[01?]{12}|[01?]{32}", pattern):
            raise ValueError("Invalid decode table")
        defaults, rows, terms = tables[-1]
        if len(pattern) != (12 if len(defaults) == 152 else 32):
            raise ValueError("Wrong decoder input width")
        (value,) = values
        if op == "row" and re.fullmatch("[01?]+", value) and len(value) == len(defaults):
            rows.append((pattern, value))
        elif op == "term" and 0 < int(value, 0) < (1 << len(defaults)):
            terms.append((pattern, int(value, 0)))
        else:
            raise ValueError(f"Malformed decoder entry {line}")
    if [len(t[0]) for t in tables] != [5, 57, 152, 9, 19, 42] or not all(r and t for _, r, t in tables):
        raise ValueError("Missing BOOM or Rocket decoder")
    return tables


def matches(pattern):
    value = int(pattern.replace("?", "0"), 2)
    mask = int("".join("0" if bit == "?" else "1" for bit in pattern), 2)
    return f"((_x &&& 0x{mask:08x}) == 0x{value:08x})"


def combine(items, op="||"):
    # Keep the syntax and elaboration depth logarithmic in the number of cubes.
    if not items:
        return "false"
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    return f"({combine(items[:mid], op)} {op} {combine(items[mid:], op)})"


def obligations(tables):
    yield "import Std.Tactic.BVDecide\nset_option maxHeartbeats 5000000\n"
    for index, (defaults, rows, terms) in enumerate(tables):
        if len(defaults) == 152:
            # The address decoder has no specified result at unmapped CSRs.
            # Check its entire output word at every specified address.
            if (
                defaults != "?" * 152
                or len(rows) != 152
                or len({pat for pat, _ in rows}) != 152
                or {int(flags, 2) for _, flags in rows} != {1 << i for i in range(152)}
            ):
                raise ValueError("Incomplete CSR address decoder")
            terms_expr = combine(
                [f"(if {matches(pat)} then 0x{word:x} else 0)" for pat, word in terms], "|||"
            )
            yield f"def csrDecode (_x : BitVec 12) : BitVec 152 := {terms_expr}\n"
            for pat, flags in rows:
                addr = int(pat, 2)
                yield f"theorem csr_{addr} : csrDecode {addr} = 0x{int(flags, 2):x} := by decide\n"
            continue
        for bit, default in enumerate(reversed(defaults)):
            products = combine([matches(pat) for pat, mask in terms if mask >> bit & 1])
            # PLA outputs with a one default are inverted after the OR plane.
            got = "!" + products if default == "1" else products

            def inputs(flag, rows=rows, bit=bit):
                return combine([matches(pat) for pat, flags in rows if flags[-1 - bit] == flag])

            if default == "?":
                ok = f"((!{inputs('1')} || out) && (!{inputs('0')} || !out))"
            else:
                # Outside explicitly unspecified rows, match the full truth
                # function including inputs absent from the table.
                expected = inputs("1") if default == "0" else "!" + inputs("0")
                ok = f"({inputs('?')} || (out == {expected}))"
            yield (
                f"theorem decoder{index}_bit{bit} (_x : BitVec 32) :\n"
                f"    let out : Bool := {got}\n    {ok} = true := by bv_decide\n"
            )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default=".tools/lean/bin/lean")
    args = parser.parse_args()
    data = subprocess.check_output(["build/meta/test-decoder", ".tools/upstream"], text=True)
    tables = export(data)
    path = Path("build/meta/Decoders.lean")
    path.write_text("\n".join(obligations(tables)))
    subprocess.run([args.lean, "-DwarningAsError=true", path], check=True)
    print("Lean verified 132 minimized instruction outputs and all 152 mapped CSR addresses")


if __name__ == "__main__":
    main()
