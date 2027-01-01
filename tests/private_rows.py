"""Generate Lean witnesses for the private SRAM outputs of both SSA graphs.

The walker suggests wire IDs and shapes. Lean checks the state slot, each
used node and its dependencies, and the width of each sampled field. The
result describes physical packets with raw data widths. Equating upstream
control expressions and projecting narrower fields are separate steps.
"""

import re
from dataclasses import dataclass

from private_certificate import parse


@dataclass
class Site:
    key: int
    slot: int
    name: str
    rows: int
    address: int
    lanes: int
    bits: int
    order: list
    old: int
    result: int
    reset: int
    writes: list
    controls: list
    intermediate: list


def sites(tile, side):
    """Read the paired geometries, retaining full data widths in each backend."""
    sig, ops, ids = parse((tile / f"{side}.ssa").read_bytes(), True)
    start = len(sig["inputs"])
    base = start + len(sig["state"])
    state = {n: (j, w) for j, (n, w) in enumerate(sig["state"])}
    reset = sig["inputs"].index(["reset", 1])
    shapes = re.findall(
        r"-- (\S+\.Memory)\ndef ramShape(\d+) : Shape := ⟨(\d+), (\d+), (\d+), (\d+), \[([^\]]+)\]⟩",
        (tile / "BoomFullTrace.lean").read_text(),
    )

    def op(i, kind):
        if not base <= i < base + len(ops) or ops[i - base][0] != kind:
            raise ValueError(f"expected opcode {kind} at wire {i} of {name}")
        return ops[i - base][2:]

    result = []
    for name, key, depth, addr, lanes, bits, order in shapes:
        key, depth, addr, lanes, bits = map(int, (key, depth, addr, lanes, bits))
        order = list(map(int, order.split(", ")))
        slot, size = state[name]
        if size % (depth * lanes):
            raise ValueError(f"non-integral SRAM geometry for {name}")
        bits = size // (depth * lanes)
        old = start + slot
        driver = ids[len(sig["outputs"]) + slot]
        outer, body, base_old = op(driver, 11)
        if base_old != old:
            raise ValueError(f"wrong held SRAM {name}")
        # Single writes have one nested mux. Multiple writes are a chain
        # of intermediate muxes and a final port folded into reset logic.
        if len(order) == 1:
            enable = op(outer, 2)[1]
            last = op(body, 11)[1]
            prev = old
        else:
            _keep, prev, final = op(body, 11)
            guard, last, _clear = op(final, 11)
            enable = op(guard, 1)[0]

        writes = [(enable, last)]
        intermediate = []
        while prev != old:
            intermediate.append(prev)
            e, w, prev = op(prev, 11)
            writes.append((e, w))
        writes.reverse()
        intermediate.reverse()
        controls = []
        for lane, (e, w) in zip(order, writes, strict=True):
            prev, index, data = op(w, 22)
            row = op(index, 5)[1]
            if lanes == 1:
                selected = data
            else:
                upper, lower, _ = op(data, 10)
                selected = (
                    lower
                    if not lane
                    else upper
                    if lane == lanes - 1
                    else op(upper, 10)[1]
                )
                data = op(selected, 12)[0]
            controls.append((e, row, data, selected))
        result.append(
            Site(
                key,
                slot,
                name,
                depth,
                addr,
                lanes,
                bits,
                order,
                old,
                driver,
                reset,
                writes,
                controls,
                intermediate,
            )
        )
    if [site.key for site in result] != list(range(96)):
        raise ValueError("incomplete SRAM attachment inventory")
    return result, sig, ops


def sources(tile, side):
    """Map a memory name to ordered (enable, address, row data, selected data) wires."""
    return {site.name: site.controls for site in sites(tile, side)[0]}


def render(site, sig, ops):
    """Construct one proof from raw SSA integer IDs, never from trusted simplifications."""
    base = len(sig["inputs"]) + len(sig["state"])

    def op(i):
        if i < base:
            raise ValueError(f"expected a gate at {i}")
        return ops[i - base]

    key = site.key
    total = site.rows * site.lanes * site.bits
    row = site.lanes * site.bits
    shape = f"rawShape{key}"
    ports = f"ports{key}"
    entries = [
        f"⟨bit tile f {e}, word tile f {a}, word tile f {x}, {l}⟩"
        for (e, a, _, x), l in zip(site.controls, site.order, strict=True)
    ]
    terms = ",\n    ".join(entries)
    reset = f"(bit tile f {site.reset})"
    old = f"(word tile f {site.old})"
    code = [
        f"""
-- {site.name}
def {shape} : BoomSRAM.Shape := ⟨{site.rows}, {site.address}, {site.lanes}, {site.bits}, {site.order}⟩
noncomputable def {ports} (f : Nat → Nat) : List Command :=
  [{terms}]

theorem raw{key} (f : Nat → Nat) :
    (edge tile rows (Ports.regs tile f) (Ports.pins tile f)).2[{site.slot}]! =
      Row.run {shape} {reset} {old} ({ports} f) := by
  rw [Row.saved drivers f {site.slot} {site.result} (by decide +kernel) (by decide +kernel)]"""
    ]
    n = len(site.controls)
    finish = []
    for j, entry in enumerate(entries):
        finish.append(f"  let p{j} : Command := {entry}")
    # Build two proofs per site. First, closeN works over abstract words
    # and bits, keeping the large graph out of simp and kernel reduction.
    # Then rawN discharges all its premises from the concrete graph.
    assumptions = []
    controls = {site.reset, *[e for e, *_ in site.controls]}
    for i in sorted(controls):
        assumptions.append(f"(flag{i} : v {i} = (b {i}).toNat)")
        code.append(
            f"  have flag{i} := Row.flag checked f {i} (by decide +kernel) (by decide +kernel)"
        )

    emitted = set()

    def gate(i):
        if i in emitted:
            return
        k, w, a, b, c = op(i)
        names = {
            0: "constant",
            1: "and",
            2: "or",
            3: "xor",
            5: "sub",
            10: "concat",
            11: "mux",
            12: "extract",
        }
        prefix = f"  have g{i}"
        if k in (21, 22):
            args = f"{i} {a} {b}" + (f" {c}" if k == 22 else "")
            code.append(
                f"{prefix} := {'readAt' if k == 21 else 'injectAt'} tile f {args} {w} "
                f"{total if k == 21 else row} (by decide +kernel) (by decide +kernel) (by decide +kernel)"
            )
        else:
            code.append(
                f"{prefix} := Row.{names[k]}At tile f {i} {w} {a} {b} {c} (by decide +kernel) (by decide +kernel)"
            )
        x, y, z = (f"(v {t})" for t in (a, b, c))
        rhs = {
            0: str(a),
            1: f"{x} &&& {y}",
            2: f"{x} ||| {y}",
            3: f"{x} ^^^ {y}",
            5: f"if {x} < {y} then 2^{w} + {x} - {y} else {x} - {y}",
            10: f"({x} * 2^{c}) ||| {y}",
            11: f"Row.mux {x} {y} {z}",
            12: f"CIRCTSSA.slice {x} {b} {w}",
            21: f"if {y} * {w} < {total} then CIRCTSSA.slice {x} ({y} * {w}) {w} else 0",
            22: f"CIRCTSSA.Memory.inject {w} {row} {x} {y} {z}",
        }[k]
        assumptions.append(f"(g{i} : v {i} = {rhs})")
        emitted.add(i)

    def cone(i, stop, seen):
        if i in stop or i in seen:
            return
        seen.add(i)
        gate(i)
        k, _w, a, b, c = op(i)
        for j in (a, b, c)[: {0: 0, 11: 3, 12: 1, 22: 3}.get(k, 2)]:
            cone(j, stop, seen)

    for j, ((e, ins), (_, a, _, x)) in enumerate(
        zip(site.writes, site.controls, strict=True)
    ):
        prior = site.intermediate[j - 1] if j else site.old
        nodes = set()
        cone(ins, {prior, a, x}, nodes)
        facts = ", ".join(f"g{k}" for k in sorted(nodes))
        finish.append(
            f"  have write{j} : word tile f {ins} = put {shape} (word tile f {prior}) p{j} := by\n"
            f"    simp only [{facts}]\n    rfl"
        )
        if j < len(site.intermediate):
            target = site.intermediate[j]
            gate(target)
            finish.append(
                f"  have stage{j} : word tile f {target} = step {shape} (word tile f {prior}) p{j} := by\n"
                f"    rw [g{target}, flag{e}, write{j}]\n    exact nextPort _ p{j} _"
            )

    _, _, outer, body, _base_old = op(site.result)
    gate(site.result)
    gate(body)
    register = [site.result, body]
    preds = [outer, op(body)[2]]
    if n > 1:
        final = op(body)[4]
        gate(final)
        register.append(final)
        preds.append(op(final)[2])
    zero = op(register[-1])[4]
    gate(zero)
    register.append(zero)
    nodes = set()
    for i in preds:
        cone(i, controls, nodes)
    facts = (
        [f"g{i}" for i in register]
        + [f"g{i}" for i in sorted(nodes)]
        + [f"flag{i}" for i in sorted(controls)]
        + ["Row.band", "Row.bor", "Row.inv", "Row.absorb"]
        + [f"write{n - 1}"]
        + [f"stage{i}" for i in range(n - 1)]
    )
    lhs = ", ".join(f"p{i}" for i in range(n - 1))
    lemma = (
        f"multiple {shape} {reset} {old} [{lhs}] p{n - 1}"
        if n > 1
        else f"single {shape} {reset} {old} p0"
    )
    finish.append(f"  simp only [{', '.join(facts)}]\n  exact {lemma}\n")

    def abstract(text):
        return text.replace("bit tile f", "b").replace("word tile f", "v")

    head, interface = code[0].split(f"theorem raw{key} ", 1)
    args = " ".join(stmt.split(" ")[0][1:] for stmt in assumptions)
    top = f"theorem close{key} (v : Nat → Nat) (b : Nat → Bool)\n    " + "\n    ".join(
        assumptions
    )
    top += f" :\n    v {site.result} = Row.run {shape} (b {site.reset}) (v {site.old}) [{abstract(terms)}] := by"
    answer = f"  exact close{key} (word tile f) (bit tile f) {args}"
    return "\n".join(
        [
            head,
            top,
            *map(abstract, finish),
            f"theorem raw{key} " + interface,
            *code[1:],
            answer,
            "",
        ]
    )


def source(name, sites, sig, ops):
    body = "".join(render(s, sig, ops) + link(s) for s in sites)
    return f"""import {name}Next
import CIRCTFrames

namespace {name}
open CIRCTSSA.Private CIRCTSSA.Private.Next CIRCTSSA.Private.Row
set_option exponentiation.threshold 1024
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
{body}
end {name}
"""


ARITIES = (1, 2, 3, 4, 5, 8)
PARTS = 8


def concat(fields):
    """Last write on the high end, allowing per-field index proofs."""
    result = fields[-1]
    for other in reversed(fields[:-1]):
        result = f"({result} ++ {other})"
    return result


def frame_rules():
    """Share offset and packet decoding lemmas across shapes and exports."""
    code = [
        """import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Iterate
import all Init.Data.String.ToSlice
import all Init.Data.String.Defs
import all Init.Data.Repr
import CIRCTRowLink

namespace CIRCTSSA.Private.Row
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
"""
    ]
    for i in range(max(ARITIES)):
        code.append(f"""
theorem numbered{i} : numbered {i} := by
  have parsed : "{i}".toNat? = some {i} := by
    simp only [String.toNat?, String.Slice.toNat?, String.Slice.isNat, String.Slice.foldl,
      ← Std.Iter.foldl_toList, String.Slice.toList_chars, String.copy_toSlice]
    rfl
  refine ⟨?_, by decide +kernel⟩
  rw [show toString ({i} : Nat) = "{i}" by rfl, parsed]
  rfl""")
    for n in ARITIES:
        seq = range(n)
        params = " ".join(
            f"(e{i} : Bool) (a{i} : BitVec s.addressBits) (x{i} : BitVec s.bits) (l{i} : Nat)"
            for i in seq
        )
        fields = [f"(Logic.frame s.addressBits s.bits e{i} a{i} x{i})" for i in seq]
        commands = ", ".join(f"⟨e{i}, a{i}.toNat, x{i}.toNat, l{i}⟩" for i in seq)
        ports = ", ".join(f"port {i} l{i}" for i in seq)
        body = concat(fields)
        w = " + ".join(["(s.bits + s.addressBits + 1)"] * n)
        code.append(f"""
theorem decode{n} (s : BoomSRAM.Shape) (r : Bool) (q : Nat)
    {params}
    (bound : {w} ≤ s.width)
    (slots : s.storage.writes = [{ports}]) :
    Row.run s r q [{commands}] =
      (Memory.packet s q r
        (bif r then BitVec.ofNat s.width 0 else BitVec.setWidth s.width {body}).toNat).apply q := by
  rw [Memory.applyPacket, Memory.ssaNext, Memory.select_eq, Row.run]
  cases r
  case true => rfl
  simp only [Bool.false_eq_true, if_false, cond_false, BitVec.toNat_setWidth_of_le bound, slots,
    hold, List.foldl_cons, List.foldl_nil]
  let packed := {body}.toNat""")
        for i in seq:
            proofs = ", ".join(
                [f"high {j}" for j in reversed(range(i))]
                + ["top" if i == n - 1 else "low"]
            )
            code.append(f"""  have eq{i} (old : Nat) := unframe s old packed {i} l{i} e{i} a{i} x{i} numbered{i}
      (by unfold packed; rw [{proofs}])""")
        code.append(
            "  unfold packed at "
            + " ".join(f"eq{i}" for i in seq)
            + "\n  simp only ["
            + ", ".join(f"eq{i}" for i in seq)
            + "]"
        )
    return "\n".join(code) + "\n\nend CIRCTSSA.Private.Row\n"


def link(site):
    k = site.key
    n = len(site.order)
    a, m = site.address, site.bits
    total = site.rows * site.lanes * m

    def flag(i):
        return f"((Logic.raw tile f {i} 1).getLsbD 0)"

    fields = []
    params = []
    facts = set()

    def bound(i, width):
        facts.add(
            f"(rawWord checked f {i} {width} (by decide +kernel) (by decide +kernel))"
        )

    def boolean(i):
        facts.add(f"(rawBit checked f {i} (by decide +kernel) (by decide +kernel))")

    boolean(site.reset)
    for (e, addr, _, x), lane in zip(site.controls, site.order, strict=True):
        value = f"(Logic.identityWord {m} (Logic.raw tile f {x} {m}))"
        data = f"{flag(e)} (Logic.raw tile f {addr} {a}) {value}"
        fields.append(f"(Logic.frame {a} {m} {data})")
        params.append(f"{data} {lane}")
        boolean(e)
        bound(addr, a)
        bound(x, m)
    r = flag(site.reset)
    q = f"(word tile f {site.old})"
    rewrites = ",\n      ".join(sorted(facts))
    return f"""
noncomputable def command{k} (f : Nat → Nat) :=
  bif {r} then BitVec.ofNat {total} 0 else BitVec.setWidth {total} {concat(fields)}

theorem physicalRow{k} (f : Nat → Nat) :
    (edge tile rows (Ports.regs tile f) (Ports.pins tile f)).2[{site.slot}]! =
      (CIRCTSSA.Memory.packet rawShape{k} {q} {r} (command{k} f).toNat).apply {q} := by
  refine Eq.trans (raw{k} f) ?_
  unfold ports{k}
  rw [{rewrites}]
  exact decode{n} rawShape{k} {r} {q}
    {" ".join(params)} (by decide +kernel) rfl
"""


BACKENDS = (("hw", "PrivateHW"), ("firrtl", "PrivateFIRRTL"))
MODULES = [
    "CIRCTWireWidth",
    "CIRCTRowLink",
    "CIRCTFrames",
    *(name + f"Links{i}Ports" for _, name in BACKENDS for i in range(PARTS)),
    *(name + "Links" for _, name in BACKENDS),
]
ROOTS = [
    "CIRCTSSA.Private.Row.bounded",
    "CIRCTSSA.Private.Row.unframe",
    "CIRCTSSA.Private.Row.single",
    "CIRCTSSA.Private.Row.multiple",
    *(f"CIRCTSSA.Private.Row.decode{arity}" for arity in ARITIES),
    *(name + f".physicalRow{i}" for _, name in BACKENDS for i in range(96)),
    *(name + ".linkedRows" for _, name in BACKENDS),
]


def aggregate(name, items):
    imports = "".join(f"import {name}Links{i}Ports\n" for i in range(PARTS))
    proofs = ",\n    ".join(f"physicalRow{s.key} f" for s in items)
    claims = " ∧\n    ".join(
        f"rowClaim f {s.slot} {s.reset} rawShape{s.key} (command{s.key} f).toNat"
        for s in items
    )
    return (
        imports
        + f"""
namespace {name}
open CIRCTSSA.Private CIRCTSSA.Private.Next
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

def rowClaim (f : Nat → Nat) (j reset : Nat) (s : BoomSRAM.Shape) (pkt : Nat) : Prop :=
  let old := Row.word tile f (tile.inputs.size + j)
  (edge tile rows (Ports.regs tile f) (Ports.pins tile f)).2[j]! =
    (CIRCTSSA.Memory.packet s old ((Logic.raw tile f reset 1).getLsbD 0) pkt).apply old

theorem linkedRows (f : Nat → Nat) :
    {claims} :=
  ⟨{proofs}⟩
end {name}
"""
    )


def compile_rows(compile_module, out, tile):
    """Build the kernel-checked memory proofs after both sets of register drivers."""
    import os
    from concurrent.futures import ThreadPoolExecutor
    from pathlib import Path

    formal = Path(__file__).resolve().parents[1] / "formal"
    for module in ("CIRCTWireWidth", "CIRCTRowLink"):
        compile_module(out, tile, module, (formal / (module + ".lean")).read_text())
    compile_module(out, tile, "CIRCTFrames", frame_rules())
    workers = min(PARTS, max(1, int(os.getenv("FC_LEAN_JOBS", "4"))))
    records = {}
    for side, name in BACKENDS:
        items, sig, ops = sites(tile, side)

        def part(i, name=name, items=items, sig=sig, ops=ops):
            code = source(name, items[i::PARTS], sig, ops)
            compile_module(out, tile, f"{name}Links{i}Ports", code)

        with ThreadPoolExecutor(max_workers=workers) as pool:
            list(pool.map(part, range(PARTS)))
        compile_module(out, tile, name + "Links", aggregate(name, items))
        records[side] = {
            "memories": len(items),
            "writes": sum(len(m.order) for m in items),
            "masked": sum(m.lanes > 1 for m in items),
            "theorem": name + ".linkedRows",
        }
    return records
