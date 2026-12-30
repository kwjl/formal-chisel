"""Read the simultaneous Rocket pipeline transition from the mixed product."""

import json
from pathlib import Path

SAIL = Path(__file__).resolve().parents[1] / "cold/sail"


def reach_views(product, out):
    from comb_proof import extract

    rtl = (product / "RocketTile.sv").read_text()
    harness = (SAIL / "ReachProbe.sv").read_text()
    view = json.loads((SAIL / "ReachViews.json").read_text())
    code = extract(
        rtl + "\n" + harness, "ReachProbe", view["inputs"], view["outputs"], "cycle", slice=True
    )
    out.write_text(
        "import Std.Tactic.BVDecide\nnamespace ReachViews\nset_option maxRecDepth 4096\n"
        + code
        + "end ReachViews\n"
    )
