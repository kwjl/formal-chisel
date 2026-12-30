"""Translate the linked Rocket ID operand flops, RF wiring and instruction buffer."""

import json
from pathlib import Path

SAIL = Path(__file__).resolve().parents[1] / "cold/sail"


def operand_views(product, out):
    from comb_proof import extract

    rtl = (product / "RocketTile.sv").read_text()
    views = json.loads((SAIL / "RocketOperandViews.json").read_text())
    pins, buf = views["capture"], views["expand"]
    probe = (SAIL / "RocketOperandProbe.sv").read_text()
    reference = (SAIL / "RocketOperandRF.sv").read_text()
    code = extract(
        rtl + "\n" + probe,
        pins["top"],
        pins["inputs"],
        pins["outputs"],
        "capture",
        slice=True,
        views=[("expand", buf["inputs"], buf["outputs"], buf["top"])],
    )
    graph = extract(
        rtl + "\n" + reference,
        "Rocket_rf_31x64",
        {},
        {},
        "rf_graph",
        topology="RocketRFRef",
    )
    # Corrupt the bypass selector and RF address independently in one
    # private input. Neither expression feeds the other at this cut.
    changed = rtl
    for before, after in [
        ("_GEN_95 ? 2'h1", "_GEN_95 ? 2'h2"),
        (".R1_addr (~_ibuf_io_inst_0_bits_inst_rs1)", ".R1_addr (~_ibuf_io_inst_0_bits_inst_rs2)"),
    ]:
        if changed.count(before) != 1:
            raise AssertionError(f"unexpected Rocket fault site {before!r}")
        changed = changed.replace(before, after)
    mutant = extract(
        changed + "\n" + probe,
        pins["top"],
        pins["inputs"],
        pins["outputs"],
        "faultyCapture",
        slice=True,
    )
    lines = [
        "import Std.Tactic.BVDecide",
        "namespace RocketOperandViews",
        "set_option maxRecDepth 30000",
        "set_option maxHeartbeats 5000000",
        code,
        graph,
        mutant,
        (SAIL / "RocketOperandFaults.lean.in").read_text(),
        "end RocketOperandViews",
    ]
    out.write_text("\n".join(lines) + "\n")
