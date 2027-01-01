"""Bind the memory valuation and the visible physical SRAM image to the same frame."""

import json
import re

from private_commands import paths
from private_rows import BACKENDS, sites

PARTS = 8


def layout(tile):
    text = (tile / "BoomFullTrace.lean").read_text()
    slots = re.findall(
        r"\(ramShape(\d+), \(fun q : State => \(BitVec.extractLsb' (\d+) (\d+) q([.12]+)\)", text
    )
    if list(range(96)) != [int(j) for j, *_ in slots]:
        raise ValueError("missing or reordered physical slots")
    order = json.loads((tile / "BoomWiring.lean").read_text().split("-- Padding order ")[1].splitlines()[0])
    with (tile / "firrtl.ssa").open("rb") as f:
        widths = dict(json.loads(f.readline())["state"])
    banks = [*sorted(tile.glob("BoomReadBank*.lean")), tile / "BoomOutputs.lean"]
    trails = {}
    for b in banks:
        for src in b.read_text().split("-- Ordered results ")[2 if b.stem == "BoomOutputs" else 1 :]:
            fields = json.loads(src.splitlines()[0])
            # Adjacent scalar fields share one slice in the materialized state.
            if not any(n.endswith(".Memory") for n in fields):
                continue
            groups = []
            for n in fields:
                if n.endswith(".Memory"):
                    groups.append((n, widths[n]))
                elif groups and not groups[-1][0]:
                    groups[-1] = (None, groups[-1][1] + widths[n])
                else:
                    groups.append((None, widths[n]))
            for n, w, off, path in paths(groups):
                if n:
                    trails[n] = (w, off, path)
    if len(trails) != 96:
        raise ValueError("SRAM readback coverage")
    return slots, order, trails


def prior(m, side, layout):
    slots, order, trails = layout
    k = m.key
    _, offset, width, fields = slots[k]
    offset, width = int(offset), int(width)
    w, off, trail = trails[m.name]
    if (w, off) != (width, offset):
        raise ValueError("SRAM readback position " + m.name)
    extract = f"BitVec.extractLsb' {off} {w} (materialize q.1 (visible q.2)){fields}"
    readback = "\n".join(f"  refine Commands.{branch} (by decide +kernel) ?_" for branch in trail)
    code = f"""
theorem snapshot{k} (q : RawState) :
    {extract} = ramShape{k}.pack (BoomSRAM.image (q.2 {k})) := by
{readback}
  exact BitVec.extractLsb'_eq_self (x := ramShape{k}.pack (visible q.2 {k}))
"""
    pos = m.old
    w = m.bits * m.rows * m.lanes
    root, tail = next(
        (v, fields[len(prefix) :])
        for prefix, v in [(".1", "c.q"), (".2.1", "c.z.1"), (".2.2", "c.d")]
        if fields.startswith(prefix)
    )
    value = f"(BitVec.extractLsb' {off} {width} {root}{tail})"
    feed = "(sources c)" if side == "hw" else "(PrivateMap.view (sources c))"
    proof = "  exact PrivateBridge.word _"
    if m.name in order:
        j = order.index(m.name)
        if side == "hw":
            # The native carrier includes arbitrary padding from the stimulus.
            target = f"Ram{j}.project (BitVec.ofNat {w} (Row.word tile {feed} {pos}))"
            return (
                code
                + f"""
theorem imageAt{k} (c : Route.Context) : {target} = {value} := by
  have h := oldWord tile {feed} {pos} {w} (Ram{j}.restore {value} (c.z.2 {w} {j}))
    (by decide +kernel) (by decide +kernel) (PrivateBridge.word _)
  rw [h, PrivateBridge.word, Ram{j}.retained]

theorem prior{k} (extra : Nat → Nat) (q : RawState) (i : Stimulus) :
    let c := current extra q i
    {target} = ramShape{k}.pack (BoomSRAM.image (q.2 {k})) :=
  Eq.trans (imageAt{k} (current extra q i)) (snapshot{k} q)
"""
            )
        proof = f"""  have input : BitVec.ofNat _ (sources c {pos}) = Ram{j}.restore {value} (c.z.2 _ {j}) :=
    PrivateBridge.word _
  refine Eq.trans (PrivateBridge.word (Ram{j}.project (BitVec.ofNat _ (sources c {pos})))) ?_
  rw [input, Ram{j}.retained]"""
    return (
        code
        + f"""
theorem imageAt{k} (c : Route.Context) :
    Row.word tile {feed} {pos} = {value}.toNat := by
  refine oldWord tile {feed} {pos} {w} {value} (by decide +kernel) (by decide +kernel) ?_
{proof}

theorem prior{k} (extra : Nat → Nat) (q : RawState) (i : Stimulus) :
    let c := current extra q i
    Row.word tile {feed} {pos} = (ramShape{k}.pack (BoomSRAM.image (q.2 {k}))).toNat :=
  Eq.trans (imageAt{k} (current extra q i)) (congrArg BitVec.toNat (snapshot{k} q))
"""
    )


def reads(name, side):
    return f"""import CIRCTPhysical
import Attached{side}Ports
namespace {name}
open BoomFullTrace CIRCTSSA.Private CIRCTSSA.Deep
set_option exponentiation.threshold 200000
set_option maxRecDepth 48000
set_option maxHeartbeats 50000000
"""


def update(m, side):
    k = m.key
    which = "CIRCTSSA.Deep." + ("native" if side == "hw" else "reference")
    f = "(sources c)" if side == "hw" else "(PrivateMap.view (sources c))"
    edge = f"(Next.edge tile rows (Ports.regs tile {f}) (Ports.pins tile {f})).2[{m.slot}]!"
    return f"""
theorem physical{k} (extra : Nat → Nat) (q : RawState) (i : Stimulus) (noise : Payload) :
    let c := current extra q i
    {edge} =
      (ramShape{k}.pack (BoomSRAM.image ((physicalStep ({which} extra) q i noise).2.2 {k}))).toNat := by
  intro c
  exact CIRCTSSA.Deep.physical connected{k} extra q i noise ramShape{k}
    {edge} (Row.word tile {f} {m.old})
    ((Logic.raw tile {f} 28 1).getLsbD 0) (bankField{k} c).toNat rfl
    (driven{k} c) (prior{k} extra q i)
    (resetWord tile {f} i.1 (by decide +kernel) (by decide +kernel) (inputAt28 c))
    (congrArg BitVec.toNat (commandField{k} c))
"""


def generate(tile, side, name, layout, items):
    code = [reads(name, side)]
    for m in items:
        code.append(prior(m, side, layout))
        if side != "hw" or m.name not in layout[1]:
            code.append(update(m, side))
    return "".join(code) + f"end {name}\n"


def compile_physical(compile_module, out, tile):
    import os
    from concurrent.futures import ThreadPoolExecutor
    from pathlib import Path

    file = Path(__file__).resolve().parents[1] / "formal/CIRCTPhysical.lean"
    compile_module(out, tile, "CIRCTPhysical", file.read_text())
    table = layout(tile)
    workers = min(6, max(1, int(os.getenv("FC_LEAN_JOBS", "4"))))
    jobs = []
    for side, name in BACKENDS:
        items = sites(tile, side)[0]
        for j in range(PARTS):
            code = generate(tile, side, name, table, items[j::PARTS])
            jobs.append((f"Store{side}{j}Ports", code))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(lambda job: compile_module(out, tile, *job), jobs))


MODULES = ["CIRCTPhysical", *(f"Store{s}{j}Ports" for s, _ in BACKENDS for j in range(PARTS))]
ROOTS = [
    *(f"CIRCTSSA.Deep.{n}" for n in ("physical", "oldWord", "resetWord")),
    *(
        f"{name}.{label}{j}"
        for _, name in BACKENDS
        for j in range(96)
        for label in ("prior", "imageAt", "snapshot")
    ),
]


def projected(tile):
    _, order, trails = layout(tile)
    items = sites(tile, "hw")[0]
    src = [
        "import ProjectedPorts\n",
        *(f"import Storehw{j}Ports\n" for j in range(PARTS)),
        """
namespace PrivateHW
open BoomFullTrace CIRCTSSA.Private CIRCTSSA.Deep
set_option maxRecDepth 48000
set_option exponentiation.threshold 200000
set_option maxHeartbeats 50000000
""",
    ]
    for m in items:
        if m.name not in order:
            continue
        k = m.key
        j = order.index(m.name)
        w = m.rows * m.lanes * m.bits
        width = trails[m.name][0]
        src.append(f"""
theorem physical{k} (extra : Nat → Nat) (q : RawState) (i : Stimulus) (noise : Payload) :
    let c := current extra q i
    Ram{j}.project (BitVec.ofNat {w}
      ((Next.edge tile rows (Ports.regs tile (sources c)) (Ports.pins tile (sources c))).2[{m.slot}]!)) =
      ramShape{k}.pack (BoomSRAM.image
        ((physicalStep (CIRCTSSA.Deep.native extra) q i noise).2.2 {k})) := by
  intro c
  have rst := resetWord tile (sources c) i.1 (by decide +kernel) (by decide +kernel) (inputAt28 c)
  have h := narrow{k} (sources c)
  have old : Ram{j}.project (BitVec.ofNat {w} (Row.word tile (sources c) {m.old})) =
      ramShape{k}.pack (BoomSRAM.image (q.2 {k})) := prior{k} extra q i
  rw [old, rst] at h
  refine Eq.trans h ?_
  exact Eq.trans (congrArg (BitVec.ofNat {width}) (connected{k} extra q i noise).2) (PrivateBridge.word _)
""")
    return "".join(src) + "end PrivateHW\n"


MODULES.append("StoreProjectedPorts")
ROOTS.extend(f"{name}.physical{j}" for _, name in BACKENDS for j in range(96))
