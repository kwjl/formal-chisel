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
TILES = ("hw.BoomTile.sv", "firrtl.BoomTile.sv")
FILES = (*TILES, "hw.NativeResponses.sv", "firrtl.NativeResponses.sv")
# Order within each independent import chain is significant. All three
# begin with dependencies supplied by the existing graph qualification.
TILE = ("BoomShell", "BoomSource", "BoomSourceTrace", "BoomElision",
        "BoomChannelsText", "BoomChannels", "BoomStatusText", "BoomStatus", "BoomOriginal",
        "BoomFIFO", "BoomFIFOText", "BoomROB", "BoomROBText")
FABRIC = ("BoomFabricSourceGraph", "BoomFabricSource", "BoomFabricSourceLink")
RAM = ("BoomMemorySource", "BoomMemorySourceProof")
COMPOSE = "BoomSourceStep"
MODULES = (*TILE, *FABRIC, *RAM, COMPOSE)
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
        ("FIFO.", "toggle packPush native reference capturedHW capturedRef"),
        ("ROB.", "priority capturedHW capturedRef"),
        ("SourceStep.", "assemble hwGeneric refGeneric hwNext refNext hwTileEq refTileEq nativeEq referenceEq trace64 qualified64"),
    ) for n in names.split()
] + [
    PREFIX + f"ROB.{side}.bank{b}" for side in ("HW", "FIRRTL") for b in (4, 5, 6)
] + [
    ns + n
    for ns, names in (
        ("BoomFabric.SourceGraph.", "wire_eq successor initial width good startBound current eval bounded"),
        ("BoomFabricSource.", "hwBytes refBytes sampled live bit controls registers outputs keep patch_eq "
                              "overlay installed generic edgeEq selected nativeEq referenceEq coupled checked"),
        ("CIRCTSSA.MemorySource.", "sourceHW sourceRef alignedOK applyCommands covered checked"),
    ) for n in names.split()
]


def check(out, tile):
    """Executable structural validation. Semantic proof obligations live in MODULES."""
    return json.loads(subprocess.check_output(
        [os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean",
         "-s131072", "-DwarningAsError=true", "--run", READER,
         *(out / name for name in TILES), tile / "hw.ssa", tile / "firrtl.ssa"],
        env=dict(os.environ, LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1", LEAN_PATH=""),
    ))


def verify(out, tile, compile_one, *, images=None):
    """Bound parallelism and only compose after all prerequisites succeed."""
    def chain(group):
        for name in group:
            compile_one(name, (ROOT / "formal" / f"{name}.lean").read_text())

    workers = min(5, max(1, int(os.getenv("FC_LEAN_JOBS", "4"))))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        tasks = [pool.submit(chain, group) for group in (RAM, TILE, FABRIC)]
        structure = pool.submit(check, out, tile)
        if images is not None:
            tasks.append(pool.submit(images))
        for task in tasks:
            task.result()
        result = structure.result()
    chain((COMPOSE,))
    return result


def replay(soc, tile):
    """Recompile only the source proofs, using the existing bank and graph proofs as imports."""
    from verify_boom_soc import compile_module

    with TemporaryDirectory() as tmp:
        out = Path(tmp)
        for name in FILES:
            shutil.copyfile(soc / name, out / name)

        def compile_one(name, src):
            compile_module(out, tile, name, src, dependencies=(soc.resolve(),))
            if (out / f"{name}.lean").read_bytes() != (soc / f"{name}.lean").read_bytes():
                raise ValueError(f"source differs from qualified module {name}")

        structure = verify(out, tile, compile_one)
        subprocess.run(
            [os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean",
             "-DwarningAsError=true", ROOT / "formal/BoomSoCAudit.lean"],
            check=True, env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (out, tile, soc))),
                                 LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1"),
        )
        return structure


if __name__ == "__main__":
    from boom_axioms import check_inputs
    soc = ROOT / "build/native-hw/soc"
    tile = ROOT / "build/native-hw/command"
    check_inputs(tile, soc)
    actual = replay(soc, tile)
    if json.loads((soc / "BoomSoC.json").read_text())["original_rtl"]["structure"] != actual:
        raise ValueError("source checker report changed")
    print(json.dumps(actual, indent=2))
