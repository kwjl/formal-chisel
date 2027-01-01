"""Link the physical SRAM commands to the actual bank fields, in the Lean kernel.

Python proposes a path in the concatenation tree. The proof checks every
branch in the elaborated bank definition, then uses the raw SSA edge theorem
for the same valuation, memory slot and ordered command.
"""

import json
from pathlib import Path

from private_rows import BACKENDS, sites

MODULES = ["CIRCTCommands", *(f"Command{side}Ports" for side, _ in BACKENDS)]
ROOTS = [
    *(
        f"CIRCTSSA.Private.Commands.{rule}"
        for rule in ("projected", "one_eq", "three_eq", "left", "right")
    ),
    *(
        f"{name}.{kind}{i}"
        for _, name in BACKENDS
        for kind in ("commandField", "driven")
        for i in range(96)
    ),
]


def paths(fields, lo=0, trail=()):
    """Propose bit offsets and paths for Logic.join's balanced concatenations."""
    if len(fields) == 1:
        name, width = fields[0]
        yield name, width, lo, trail
    else:
        i = len(fields) // 2
        suffix = fields[i:]
        yield from paths(fields[:i], lo + sum(w for _, w in suffix), (*trail, "left"))
        yield from paths(suffix, lo, (*trail, "right"))


def match_field(m, suffix, width, offset, trail, proj, feed):
    key = m.key
    source = f"(command{key} {feed})"
    packet = source
    total = m.bits * m.rows * m.lanes
    bank = f"from{suffix} c"
    steps = [f"  unfold bankField{key} from{suffix}"]
    steps.extend(
        f"  refine Commands.{branch} (by decide +kernel) ?_" for branch in trail
    )
    steps.append("  refine Eq.trans BitVec.extractLsb'_eq_self ?_")
    if proj is None:
        if width != total:
            raise ValueError(f"unprojected width mismatch at {m.name}")
        if suffix is None:
            bank = "(immediate c).1"
            steps = [
                f"  exact selectQueue{key} {feed} (edge tile rows (Ports.regs tile {feed}) (Ports.pins tile {feed})).2"
            ]
        else:
            steps.append("  rfl")
        packet = f"(bankField{key} c)"
    else:
        rule = {1: "one", 3: "three"}[len(m.order)]
        source = f"Commands.{rule} PrivateMap.row{proj} {m.address} {width} {source}"
        args = [f"((Logic.raw tile {feed} {m.reset} 1).getLsbD 0)"]
        for e, a, _, x in m.controls:
            args.extend(
                [
                    f"((Logic.raw tile {feed} {e} 1).getLsbD 0)",
                    f"(Logic.raw tile {feed} {a} {m.address})",
                    f"(Logic.raw tile {feed} {x} {m.bits})",
                ]
            )
        steps.append(
            f"  exact (Commands.{rule}_eq (total := {total}) PrivateMap.row{proj} {width} "
            + " ".join(args)
            + " (by decide +kernel)).symm"
        )
    old = f"(Row.word tile {feed} {m.old})"
    rst = f"((Logic.raw tile {feed} {m.reset} 1).getLsbD 0)"
    field = f"bankField{key} c = {source}"
    update = f"""(edge tile rows (Ports.regs tile {feed}) (Ports.pins tile {feed})).2[{m.slot}]! =
      (CIRCTSSA.Memory.packet rawShape{key} {old} {rst} {packet}.toNat).apply {old}"""
    body = f"  rw [commandField{key}]\n  exact physicalRow{key} {feed}"
    if proj is not None:
        # The logical field cannot recover discarded padding. State both facts
        # with the same physical packet instead of inventing a padded inverse.
        update += f" ∧\n    {field}"
        body = f"  exact ⟨physicalRow{key} {feed}, commandField{key} c⟩"
    proof = "\n".join(steps)
    return f"""
-- {m.name}
noncomputable def bankField{key} (c : Route.Context) : BitVec {width} :=
  BitVec.extractLsb' {offset} {width} ({bank})

theorem commandField{key} (c : Route.Context) :
    {field} := by
{proof}

theorem driven{key} (c : Route.Context) :
    {update} := by
{body}
"""


def generate(tile, side, name):
    items = {m.name: m for m in sites(tile, side)[0]}
    with (tile / "firrtl.ssa").open("rb") as stream:
        widths = dict(json.loads(stream.readline())["state"])
    order = json.loads(
        (tile / "BoomWiring.lean")
        .read_text()
        .split("-- Padding order ")[1]
        .splitlines()[0]
    )
    projections = {n: i for i, n in enumerate(order)} if side == "hw" else {}
    feed = "(sources c)" if side == "hw" else "(PrivateMap.view (sources c))"
    code = [
        f"""import CIRCTCommands
import {name}Links
import Group{side}
import CIRCTOutbound

namespace {name}
open CIRCTSSA.Private CIRCTSSA.Private.Next
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
"""
    ]
    banks = set()
    for module in sorted(tile.glob("BoomReadBank*.lean")):
        suffix = module.stem.removeprefix("BoomReadBank")
        names = json.loads(
            module.read_text().split("-- Ordered results ")[1].splitlines()[0]
        )
        for n, width, offset, trail in paths([(n, widths[n]) for n in names]):
            if n.endswith(".Memory"):
                banks.add(suffix)
                m = items.pop(n)
                code.append(
                    match_field(
                        m, suffix, width, offset, trail, projections.get(n), feed
                    )
                )
    for key, offset in ((2, 364), (3, 11), (4, 0)):
        n = next(n for n, m in items.items() if m.key == key)
        code.append(match_field(items.pop(n), None, widths[n], offset, (), None, feed))
    if items:
        raise ValueError(f"missing memory banks: {list(items)}")
    code.append(f"end {name}\n")
    return "".join(code), {
        "memories": 96,
        "projected": len(projections),
        "banks": len(banks),
    }


def compile_commands(compile_module, out, tile):
    formal = Path(__file__).resolve().parents[1] / "formal"
    compile_module(
        out, tile, "CIRCTCommands", (formal / "CIRCTCommands.lean").read_text()
    )
    records = {}
    for side, name in BACKENDS:
        text, records[side] = generate(tile, side, name)
        compile_module(out, tile, f"Command{side}Ports", text)
    return records
