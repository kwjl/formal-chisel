"""Check both original BoomTile and fabric exports against the source proofs."""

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
SOURCES = ("BoomTile.sv", "NativeResponses.sv", "NativeMemory.sv",
           "NativeFabric.sv", "NativeDevices.sv", "NativePlatform.sv")
FILES = tuple(f"{side}.{source}" for source in SOURCES for side in ("hw", "firrtl"))
# Order within each independent import chain is significant. All three
# begin with dependencies supplied by the existing graph qualification.
TILE = ("BoomShell", "BoomSource", "BoomSourceTrace", "BoomElision",
        "BoomChannelsText", "BoomChannels", "BoomStatusText", "BoomStatus", "BoomOriginal",
        "BoomFIFO", "BoomFIFOText", "BoomROB", "BoomROBText", "BoomMore")
FABRIC = ("BoomFabricSourceGraph", "BoomFabricSource", "BoomFabricSourceLink",
          "BoomBus", "BoomBusPorts", "BoomBusGates", "BoomBusLink")
RAM = ("BoomMemorySource", "BoomMemorySourceProof", "BoomReadSV", "BoomReadTrace", "BoomPipeLink")
PRIVATE = ("BoomWriters", "BoomCommand", "BoomCommandLane", "BoomCommandTerms")
COMMANDS = ("BoomCommandHW", "BoomCommandFIRRTL")
DEVICES = ("BoomDevicesGates", "BoomDevices", "BoomDevicesBanks", "BoomDevicesControl", "BoomDevicesLink")
MANAGER = ("BoomManager", "BoomManagerTables", "BoomManagerLink")
COMPOSE = ("BoomSourceStep", "BoomInbound", "BoomInboundText", "BoomNative")
FINAL = ("BoomSharedWrites", "BoomVerified")
MODULES = (*TILE, *FABRIC, *RAM, *PRIVATE, *COMMANDS, *DEVICES, *MANAGER, *COMPOSE, *FINAL)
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
        ("More.",
         "static highPriority lowPriority headPriority tailPriority swap HW.bank1 HW.bank2 HW.bank3 "
         "FIRRTL.bank1 FIRRTL.bank2 FIRRTL.bank3 capturedHW capturedRef checked"),
        ("Inbound.",
         "recover HW.bHolds HW.bCommand HW.dHolds HW.dCommand HW.installed FIRRTL.bHolds "
         "FIRRTL.bCommand FIRRTL.dHolds FIRRTL.dCommand FIRRTL.installed capturedHW capturedRef"),
        ("Native.",
         "patchEq fields hwGeneric refGeneric hwNext refNext hwTileEq refTileEq nativeEq referenceEq trace64 qualified64"),
        ("SourceStep.", "assemble hwGeneric refGeneric hwNext refNext hwTileEq refTileEq nativeEq referenceEq trace64 qualified64"),
    ) for n in names.split()
] + [
    PREFIX + f"ROB.{side}.bank{b}" for side in ("HW", "FIRRTL") for b in (4, 5, 6)
] + [
    ns + n
    for ns, names in (
        ("CIRCTSSA.Writers.",
         "gateSound sound glue hwSlots refSlots follows updates installed native reference nativeEq "
         "referenceEq checked"),
        ("CIRCTSSA.Command.",
         "bound gate low oneXor parity44 copies repeated spine aliases issued bitTest activeBit "
         "conjunction maskedEq guardEq singleBit modeBit correct sampled put installed holds stable"),
        ("CIRCTSSA.Command.HW.",
         "count original order valid5 valid21 valid31 valid44 valid56 valid68 valid79 valid90 "
         "valid94 valid95 checked actual"),
        ("CIRCTSSA.Command.FIRRTL.",
         "count original order valid5 valid21 valid31 valid44 valid56 valid68 valid79 valid90 "
         "valid94 valid95 checked actual"),
        ("BoomDevices.Gate.",
         "sound"),
        ("BoomDevices.",
         "hwBytes refBytes hwWriter refWriter oneBit resetEq writeEq weEq beatEq goEq bothEq "
         "eitherEq invEq selEq dataEq keepEq updateEq written released laneEq mergeEq ctxEq hartEq "
         "contexts0 contexts8 contexts16 contexts24 contexts32 contexts40 contexts48 contexts56 "
         "contexts64 contexts72 contexts80 contexts88 contexts96 contexts104 contexts112 contexts120 "
         "contexts harts0 harts8 harts16 harts24 harts32 harts40 harts48 harts56 harts claims "
         "completes timeEq priorityEq pathEq takeEq skipEq doneEq raiseEq serviceEq priorityDEq "
         "timeDEq pendingEq presentEq referencePresentEq writerEq foldEq installEq coverage "
         "installed generic patchEq nativeEq referenceEq checked"),
        ("BoomManager.",
         "normalize hwBytes refBytes signal group388Valid group444Valid group500Valid group559Valid "
         "group615Valid group671Valid group727Valid group751Valid group807Valid group863Valid "
         "group919Valid group975Valid group1031Valid group1087Valid group1143Valid released fullMask "
         "globalsValid resultValid verified covered membership sampled installEq installed generic "
         "patchEq nativeEq referenceEq checked"),
        ("CIRCTSSA.SharedWrites.", "put weaken sweep channels devices manager complete"),
        ("CIRCTSSA.Shell.Verified.",
         "align nativeCommands referenceCommands commands updateEq hwTileEq refTileEq "
         "nativeControl referenceControl nativeEq referenceEq trace64 qualified64"),
        ("BoomBus.",
         "hwBytes refBytes bistable band bor bxor inv mux muxB packed resultBit choice decoder room "
         "input1235 input1236 input1237 input1238 input1239 input1240 input1241 input1242 input1243 "
         "input1244 input1245 input1246 input1247 input1248 input1249 input1250 input1251 input1252 "
         "input1253 input1254 input1255 input1256 input1257 input1258 input34 input31411 input31367 "
         "input32219 input31392 input86602 input31277 input23 input24 input25 input26 input27 input28 "
         "input29 input30 input31 input32 input33 wire31217 wire31218 wire31414 wire31273 wire31231 "
         "wire31251 wire86402 wire31684 wire31703 wire31715 wire31700 wire31711 wire31729 wire31253 "
         "wire31270 wire31264 wire31689 wire31694 wire31707 wire31709 wire31721 wire31722 wire31727 "
         "wire86266 wire86287 wire86285 wire86304 wire86306 wire86307 wire86308 wire86310 wire86311 "
         "wire86339 wire86340 wire86341 reunion swapped inputLast inputResp wire86318 wire86322 "
         "wire86326 wire86334 wire86358 wire86365 wire86367 wire86369 wire86370 wire86373 wire86376 "
         "wire86377 wire86382 wire86438 wire86442 wire86455 wire86456 wire86457 wire86460 wire86463 "
         "wire86464 wire86466 wire86467 wire86471 wire86494 wire86497 wire86498 wire86519 wire86527 "
         "wire86545 wire86548 wire86554 wire86557 bcond wire86423 wire86429 wire86434 wire86453 "
         "wire86490 wire86513 wire86522 wire86526 wire86534 wire86544 wire86552 wire86563 wire86568 "
         "wire86575 wire86580 wire86587 wire86593 wire86600 wire86607 wire86618 wire86623 wire86627 "
         "wire86633 wire86640 sampled outputsEq registers yieldAt portsEq installEq overlayEq "
         "installed generic patchEq nativeEq referenceEq coupled checked"),
        ("CIRCTSSA.MemorySource.ReadSV.",
         "nativeBytes referenceBytes nativePipes referencePipes pins read simulate allPorts checked"),
        ("CIRCTSSA.PipeLink.",
         "hwSlots refSlots hwOrder refOrder value address flag clearEq registers keep installed "
         "native reference nativeEq referenceEq checked"),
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
        ram = pool.submit(chain, RAM)
        fabric = pool.submit(chain, FABRIC)
        tile_proofs = pool.submit(chain, TILE)
        structure = pool.submit(check, out, tile)
        image_check = pool.submit(images) if images is not None else None
        ram.result()
        commands = pool.submit(chain, PRIVATE)
        fabric.result()
        pending = [pool.submit(chain, group) for group in (DEVICES, MANAGER)]
        commands.result()
        pending.extend(pool.submit(chain, (name,)) for name in COMMANDS)
        tile_proofs.result()
        pending.append(pool.submit(chain, COMPOSE))
        for task in pending:
            task.result()
        if image_check is not None:
            image_check.result()
        result = structure.result()
    chain(FINAL)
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
