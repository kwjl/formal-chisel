"""Check the two original BoomTile exports independently of the normalized graph reader."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
READER = ROOT / "formal/CheckBoomSource.lean"
FILES = ("hw.BoomTile.sv", "firrtl.BoomTile.sv")
MODULES = ("BoomShell", "BoomSource", "BoomSourceTrace", "BoomElision",
           "BoomChannelsText", "BoomChannels", "BoomStatusText", "BoomStatus", "BoomOriginal")
PREFIX = "CIRCTSSA.Shell."
ROOTS = [
    PREFIX + ns + n
    for ns, names in (
        ("", "constant guard polarity clipped narrow driver outputPin captured sameWrite exactEdge "
             "hwChecked refChecked snapshotEq hwTileEq refTileEq nativeEq referenceEq trace64"),
        ("Source.", "hwHeader hwProcess hwGuards sameBytes hwParsed refParsed"),
        ("Elision.", "source reset invariant after eliminated"),
        ("Channels.", "checked reversed invert sink sourceHW sourceRef"),
        ("Status.", "checked atHead foldZeros native reference outputsHW outputsRef"),
        ("Original.", "snapshotEq hwTileEq refTileEq supported acceptsHW acceptsRef nativeEq referenceEq trace64 qualified64"),
    ) for n in names.split()
]


def check(out, tile):
    """Executable structural validation. Semantic proof obligations live in MODULES."""
    return json.loads(subprocess.check_output(
        [os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean",
         "-s131072", "-DwarningAsError=true", "--run", READER,
         *(out / name for name in FILES), tile / "hw.ssa", tile / "firrtl.ssa"],
        env=dict(os.environ, LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1", LEAN_PATH=""),
    ))


def replay(soc, tile):
    """Recompile only the source proofs, using the existing bank and graph proofs as imports."""
    from verify_boom_soc import compile_module

    with TemporaryDirectory() as tmp:
        out = Path(tmp)
        for name in FILES:
            shutil.copyfile(soc / name, out / name)
        for name in MODULES:
            src = (ROOT / "formal" / f"{name}.lean").read_text()
            compile_module(out, tile, name, src, dependencies=(soc.resolve(),))
            if (out / f"{name}.lean").read_bytes() != (soc / f"{name}.lean").read_bytes():
                raise ValueError(f"source differs from qualified module {name}")
        subprocess.run(
            [os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean",
             "-DwarningAsError=true", ROOT / "formal/BoomSoCAudit.lean"],
            check=True, env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (out, tile, soc))),
                                 LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1"),
        )


if __name__ == "__main__":
    from boom_axioms import check_inputs
    soc = ROOT / "build/native-hw/soc"
    tile = ROOT / "build/native-hw/command"
    check_inputs(tile, soc)
    with ThreadPoolExecutor(max_workers=1) as pool:
        structural = pool.submit(check, soc, tile)
        replay(soc, tile)
        actual = structural.result()
    if json.loads((soc / "BoomSoC.json").read_text())["original_rtl"]["structure"] != actual:
        raise ValueError("source checker report changed")
    print(json.dumps(actual, indent=2))
