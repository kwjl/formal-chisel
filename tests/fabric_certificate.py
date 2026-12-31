"""Generate untrusted packed witnesses for the Lean fabric reset proof.

The Lean kernel checks every operand width, topological dependency,
abstract cell and required output. The original independent decimal
decoder additionally compares all fields to both source files.
"""

from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal
import os
import re

PAGE = 256


def tree(items):
    if len(items) == 1:
        return f".leaf 0x{items[0][1]:x}"
    m = len(items) // 2
    return f".node {items[m - 1][0]} ({tree(items[:m])}) ({tree(items[m:])})"


def pages(data, width):
    parts = []
    for start in range(0, len(data), PAGE):
        val = 0
        for i, x in enumerate(data[start : start + PAGE]):
            if not 0 <= x < 1 << width:
                raise ValueError("fabric field does not fit page")
            val |= x << (width * i)
        parts.append((start + PAGE - 1, val))
    return tree(parts or [(0, 0)])


def literal(sig, code):
    code = code.decode("ascii")
    body, results = code.split("outputs\n")

    # A large ROM can have a 78,910-digit decimal literal. Keep the
    # interpreter-wide integer parsing limit intact.
    def number(word):
        if not word.isdecimal():
            raise ValueError("malformed replay field")
        return int(word) if len(word) < 640 else int(Decimal(word))

    ops = [list(map(number, line.split())) for line in body.splitlines()]
    results = list(map(number, results.split()))
    widths = [w for _, w in sig["inputs"] + sig["state"]]
    rst = sig["inputs"].index(["reset", 1])
    first = len(widths)
    # Mirror RTLReset.Cell for the untrusted witness. 0 and 1 denote
    # any and bit, 2+n denotes an exact constant n.
    val = [int(w == 1) for w in widths]
    val[rst] = 3
    rows = [0] * first
    lits = []
    extra = []
    for i, (k, w, x, y, z) in enumerate(ops, first):
        a, b, c = [val[j] if j < i else 0 for j in [x, y, z]]
        if k == 0:
            d = x + 2
        elif k == 1:
            d = 2 if a == 2 or b == 2 else 3 if a == b == 3 else int(1 <= max(a, b) <= 3)
        elif k == 2:
            d = 0 if min(a, b) == 0 or max(a, b) > 3 else 3 if max(a, b) == 3 else 2 if a == b == 2 else 1
        elif k == 3:
            d = (
                b
                if a == 2
                else a
                if b == 2
                else 2
                if a == b == 3
                else int(0 < min(a, b) and max(a, b) <= 3)
            )
        elif k == 10:
            d = 2 if a == b == 2 else 0
        elif k == 11:
            d = (
                b
                if a == 3
                else c
                if a == 2
                else b
                if b == c and b <= 3
                else int(0 < min(b, c) and max(b, c) <= 3)
            )
        elif k == 12:
            d = int(w == 1)
        elif k == 13:
            d = 2 if a == 2 else 0
        elif k in [14, 15, 16, 17]:
            d = 1
        else:
            d = 0
        if d > 3 and k != 0:
            extra.append((i, d - 2))
        val.append(d)
        widths.append(w)
        if k > 23:
            raise ValueError("unrecognized replay opcode")
        # Keep normal instructions within 56 bits. A sparse side table
        # carries large constants at their exact SSA index.
        if not k and x >= 131072:
            lits.append((i, x))
            x = 0
            k = 31
        if max(x, y, z) >= 131072:
            raise ValueError("fabric index exceeds packed operand width")
        rows.append((k << 51) + (x << 34) + (y << 17) + z)
    cells = [(x if x < 4 else 4 if i >= first and not ops[i - first][0] else 5) for i, x in enumerate(val)]
    return f"⟨{pages(rows, 56)},\n{pages(widths, 19)},\n{tree(lits or [(0, 0)])},\n{pages(cells, 3)},\n{tree(extra or [(0, 0)])},\n{pages(results, 17)}⟩"


def blocks(sig, operations):
    """Prove adjacent slices, then join them in a balanced binary tree."""
    lines = ["-- Reset certificate blocks"]

    def split(group, fn, a, b):
        def certify(a, b):
            if b - a <= 200:
                name = f"{group}{a}"
                lines.append(f"theorem {name} : allAux {fn} {a} {b - a} = true := by decide +kernel")
                return f"(slice {name})"
            m = (a + b) // 2
            left, right = certify(a, m), certify(m, b)
            return f"(splice {left} {right})"

        proof = certify(a, b)
        lines.append(f"theorem {group} : Slice {fn} {a} {b} :=\n  {proof}\n")

    initial = len(sig["inputs"]) + len(sig["state"])
    ports = sum(n.startswith("mem_axi4_0_") or n == "fault" for n, w in sig["outputs"])
    split("ins", "source.inputOK", 0, initial)
    split("ops", "source.table.testOp", initial, initial + operations)
    split("ssa", "(raw.matchesAt source)", initial, initial + operations)
    split("res", "source.resultOK", 0, len(sig["outputs"]) + len(sig["state"]))
    split("ext", "source.portOK", 0, ports)
    lines.append(
        "theorem validSource : source.valid = true :=\n  Source.certify (by decide +kernel) ins ops res ext\n"
    )
    return "\n".join(lines)


def compile_fabric(compile_module, out, tile, source):
    """Build the table once and divide row proofs among bounded Lean workers.

    A single final kernel theorem composes all pieces across the exact
    endpoints. The split changes scheduling only. No module is reused.
    """
    header, body = source.split("-- Reset certificate blocks\n")
    rows = re.findall(r"^theorem \w+ : allAux .+$", body, flags=re.M)
    if not rows:
        raise ValueError("missing fabric kernel blocks")
    body = re.sub(r"^theorem \w+ : allAux .+\n", "", body, flags=re.M)
    compile_module(out, tile, "BoomFabricData", header + "end BoomFabric\n")
    names = [f"BoomFabricPart{i}" for i in range(8)]
    workers = min(len(names), max(1, int(os.getenv("FC_LEAN_JOBS", "4"))))
    common = """
namespace BoomFabric
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
open RTLReplay BoomSRAM FabricReset.Cert
"""

    def run(i):
        part = "import BoomFabricData\n" + common + "\n".join(rows[i :: len(names)]) + "\nend BoomFabric\n"
        compile_module(out, tile, names[i], part)

    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(run, range(len(names))))
    imports = "".join(f"import {name}\n" for name in names)
    compile_module(out, tile, "BoomFabric", imports + common + body)
