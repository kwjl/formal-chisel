"""Certify the ten HW row projections and commute them through the SSA writes."""

import json
from pathlib import Path

from private_rows import sites

MODULES = ["CIRCTProjected", "ProjectedPorts"]
KEYS = (5, 6, 10, 12, 30, 31, 32, 33, 86, 94)
ROOTS = [
    *(
        f"CIRCTSSA.Private.Projected.{n}"
        for n in ("observe", "commute", "step", "carry", "one", "three")
    ),
    *(f"PrivateHW.narrow{i}" for i in KEYS),
]


def layout(j, data):
    from state_layout import _runs

    r, m, k = data["rows"], data["native"], data["reference"]
    fields = _runs(data["fields"])
    code = [
        f"""
theorem rowMap{j} : Projected.Layout {r} {m} {k} PrivateMap.row{j} Ram{j}.project := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro x
  unfold PrivateMap.row{j} Ram{j}.project"""
    ]
    # Each projected memory concatenates extracts, highest row first.
    # Check each field's exact position in that tree, from the low end.
    for row in range(r):
        code.append("  refine Projected.cover ?_ ?_")
        for index in reversed(range(len(fields))):
            if index:
                prefix = "  · " if index == len(fields) - 1 else "    "
                n = fields[len(fields) - 1 - index][1]
                total = sum(w for _, w in fields[-index:])
                code.append(
                    prefix + f"refine Projected.glue (m := {total}) (n := {n}) ?_ ?_"
                )
        for n, (start, length) in enumerate(reversed(fields)):
            pos = (row + 1) * len(fields) - 1 - n
            indent = "  · " if len(fields) == 1 else "    "
            proof = ["refine Commands.left (by decide +kernel) ?_" for _ in range(pos)]
            if pos + 1 < r * len(fields):
                proof.append("refine Commands.right (by decide +kernel) ?_")
            proof.append("refine Eq.trans BitVec.extractLsb'_eq_self ?_")
            proof.append(
                f"exact (Projected.inner (n := {length}) (a := {start}) (b := {m}) x (by decide +kernel) {row * m}).symm"
            )
            code.append(indent + "\n    ".join(proof))
    code.append("  exact fun _ h => False.elim (Nat.not_lt_zero _ h)")
    return "\n".join(code)


def narrow(j, s, k):
    n, a, m = s.key, s.address, s.bits
    w, v = s.rows * m, s.rows * k
    rule = {1: "one", 3: "three"}[len(s.order)]
    q = f"(Row.word tile f {s.old})"
    old = f"(Ram{j}.project (BitVec.ofNat {w} {q})).toNat"
    cmd = f"(Commands.{rule} PrivateMap.row{j} {a} {v} (command{n} f)).toNat"
    reset = f"((Logic.raw tile f {s.reset} 1).getLsbD 0)"
    terms = "\n    ".join(
        f"((Logic.raw tile f {e} 1).getLsbD 0) (Logic.raw tile f {b} {a}) (Logic.raw tile f {x} {m})"
        for e, b, _, x in s.controls
    )
    return f"""

-- {s.name}
theorem narrow{n} (f : Nat → Nat) :
    Ram{j}.project (BitVec.ofNat {w}
      ((edge tile rows (Ports.regs tile f) (Ports.pins tile f)).2[{s.slot}]!)) =
    BitVec.ofNat {v} ((CIRCTSSA.Memory.packet ramShape{n}
      {old} {reset} {cmd}).apply {old}) := by
  refine Eq.trans (congrArg (fun z => Ram{j}.project (BitVec.ofNat {w} z)) (physicalRow{n} f)) ?_
  exact Projected.{rule} rowMap{j} {a} {q} {reset}
    {terms} (by decide +kernel) (by decide +kernel)
"""


def generate(tile):
    layout_data = json.loads(
        (tile / "StateLayout.lean")
        .read_text()
        .split("-- State map ")[1]
        .splitlines()[0]
    )["memories"]
    names = json.loads(
        (tile / "BoomWiring.lean")
        .read_text()
        .split("-- Padding order ")[1]
        .splitlines()[0]
    )
    items = {m.name: m for m in sites(tile, "hw")[0]}
    if sorted(items[n].key for n in names) != list(KEYS):
        raise ValueError("unexpected set of projected SRAMs")
    code = [
        """import CIRCTProjected
import PrivateHWLinks

namespace PrivateHW
open CIRCTSSA.Private CIRCTSSA.Private.Next BoomFullTrace
set_option exponentiation.threshold 4096
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
"""
    ]
    for j, name in enumerate(names):
        data = layout_data[name]
        code += [layout(j, data), narrow(j, items[name], data["reference"])]
    return "".join(code) + "end PrivateHW\n"


def compile_projected(compile_module, out, tile):
    formal = Path(__file__).resolve().parents[1] / "formal"
    compile_module(
        out, tile, "CIRCTProjected", (formal / "CIRCTProjected.lean").read_text()
    )
    compile_module(out, tile, "ProjectedPorts", generate(tile))
    return len(KEYS)
