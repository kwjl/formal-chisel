"""Full paired-graph transport, packed RTL and trace evidence."""

import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
READER = ROOT / "formal/CheckGraphFiles.lean"
MODULES = ("GraphWire", "GraphImages", "SVExpression", "SVModule", "SVProjection", "SVTrace")
FILES = tuple(f"{m}.{ext}" for m in ("TileHW", "TileRef", "FabricHW", "FabricRef")
              for ext in ("fcg", "sv"))
ROOTS = [
    *("CIRCTSSA.Wire." + n for n in ("putFast", "roundtrip", "exactBytes", "injective")),
    *("CIRCTSSA.Images." + n for n in ("hwIdentity", "refIdentity")),
    *("CIRCTSSA.SV." + n for n in (
        "orderInt", "redTree", "replicateStep", "primitive", "allWires", "correct",
        "pinsCorrect", "loaded", "controllerEq", "hw64", "ref64", "replay", "executeImage",
        "trace64", "qualified64",
    )),
    *(f"{s}.Pins.{n}" for s in ("PrivateHW", "PrivateFIRRTL")
      for n in ("first_generic", "firstEq", "frame", "machineEq")),
]


def check(out, tile, *, emit=False, capture_output=False):
    """Read the actual graph declarations in Lean and compare every exported field."""
    out, tile = out.resolve(), tile.resolve()
    subprocess.run(
        [os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean",
         "-s131072", "-DwarningAsError=true", "--run", READER, tile, "emit" if emit else "verify"],
        cwd=out, check=True, text=True, capture_output=capture_output,
        env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (out, tile))),
                 LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1"),
    )


if __name__ == "__main__":
    check(ROOT / "build/native-hw/soc", ROOT / "build/native-hw/command")
