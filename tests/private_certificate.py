"""Propose the two normalized BoomTile graphs and a live-wire certificate.

The two tables are packed separately. Never use the result of the
reachability search as evidence that a dependency can be dropped.
"""

from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal
import json
import os

from circt_ssa import TAGS
from fabric_certificate import pages, tree

BITS = 19
LIMIT = 1 << BITS
PARTS = 16


def parse(text, named):
    header, body = text.split(b"\n", 1)
    sig = json.loads(header)
    code, results = body.decode("ascii").split("outputs\n")
    ids = [int(i) for i in results.split()]
    if len(ids) != len(sig["outputs"]) + len(sig["state"]):
        raise ValueError("incomplete private yields")
    rows = []
    for line in code.splitlines():
        tag, w, a, b, c = line.split()
        k = TAGS[tag] if named else int(tag)
        if not 0 <= k <= (27 if named else 23) or not all(x.isdecimal() for x in (w, a, b, c)):
            raise ValueError("invalid private operation")
        # ROMs can exceed the interpreter's decimal string conversion limit.
        rows.append((k, int(w), int(Decimal(a)), int(b), int(c)))
    return sig, rows, ids


def table(sig, operations, ids):
    widths = [w for n, w in sig["inputs"] + sig["state"]]
    rows = [0] * len(widths)
    constants = []
    for k, w, a, b, c in operations:
        widths.append(w)
        if k == 0 and a >= LIMIT:
            constants.append((len(rows), a))
            k, a = 31, 0
        if max(a, b, c) >= LIMIT:
            raise ValueError("private operand overflow")
        rows.append((k << 57) | (a << 38) | (b << 19) | c)
    return f"⟨{pages(rows, 62)},\n{pages(widths, BITS)},\n{tree(constants or [(0, 0)])},\n{pages(ids, BITS)}⟩"


def witness(sig, operations, ids, feedback):
    ins, outs, state = (sig[k] for k in ("inputs", "outputs", "state"))
    base = len(ins) + len(state)
    selected = {j for j, (n, _) in enumerate(state) if n in feedback}
    if len(selected) != len(feedback) or len(dict(state)) != len(state):
        raise ValueError("missing or duplicate private state")
    used = set(ids[:len(outs)])
    used.update(ids[len(outs) + j] for j in selected)
    for j in reversed(range(len(operations))):
        if base + j not in used:
            continue
        k, _, a, b, c = operations[j]
        if k:
            used.add(a)
            if k not in (12, 13, 20, 23):
                used.add(b)
            if k in (11, 22):
                used.add(c)
    # Preserve all requested state slots even on the side that ignores some.
    # Do not add other state inputs to the mask to conceal a missing update.
    return [1] * len(ins) + [int(j in selected) for j in range(len(state))] + [
        int(base + i in used) for i in range(len(operations))
    ]


def data(named, replay, feedback):
    a, ops, pins = parse(named, True)
    b, target, ids = parse(replay, False)
    if a != b or len(ops) != len(target):
        raise ValueError("inconsistent private exports")
    mask = witness(a, ops, pins, feedback)
    ins, outs, regs = ([w for n, w in a[k]] for k in ("inputs", "outputs", "state"))
    base = len(ins) + len(regs)
    term = f"""⟨#{ins}, #{outs}, {len(regs)}, {len(ops)},
{table(a, ops, pins)},
{table(b, target, ids)},
{pages(mask, 1)}⟩"""
    return term, dict(inputs=len(ins), outputs=len(outs), state=len(regs),
                      operations=len(ops), live_operations=sum(mask[base:]),
                      live_state=sum(mask[len(ins):base]))


def context(name):
    return f"""
namespace {name}
open CIRCTSSA.Private FabricReset.Cert
set_option maxHeartbeats 12000000
set_option maxRecDepth 180000
"""


def certificates(stats):
    rows = []
    proofs = []

    def split(field, a, b):
        fn = "tile." + field
        if b - a <= 192:
            lemma = field + str(a)
            rows.append(f"theorem {lemma} : allAux {fn} {a} {b-a} = true := by decide +kernel")
            return f"(slice {lemma})"
        mid = (a + b) // 2
        return f"(splice {split(field, a, mid)} {split(field, mid, b)})"

    base = stats["inputs"] + stats["state"]
    for field, a, b in [
        ("checkInput", 0, base),
        ("checkOp", base, base + stats["operations"]),
        ("checkPin", 0, stats["outputs"] + stats["state"]),
    ]:
        proof = split(field, a, b)
        proofs.append(f"theorem {field} : Slice tile.{field} {a} {b} :=\n  {proof}")
    return rows, "\n".join(proofs) + """
theorem checked : tile.Checked :=
  ⟨rfl, rfl, checkInput, checkOp, checkPin⟩
"""


def compile_private(compile_module, out, tile, name, term, stats):
    header = context(name)
    end = f"\nend {name}\n"
    compile_module(out, tile, name + "Data", "import CIRCTPrivate\n" + header +
                   "noncomputable def tile : Design := " + term + end)
    rows, proof = certificates(stats)
    parts = [name + "Part" + str(i) for i in range(PARTS)]

    def run(i):
        code = f"import {name}Data\n" + header + "\n".join(rows[i::PARTS]) + end
        compile_module(out, tile, parts[i], code)

    workers = min(PARTS, max(1, int(os.getenv("FC_LEAN_JOBS", "4"))))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(run, range(PARTS)))
    imports = "".join(f"import {part}\n" for part in parts)
    compile_module(out, tile, name, imports + header + proof + end)
