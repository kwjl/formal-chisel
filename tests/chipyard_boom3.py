#!/usr/bin/env python3
"""BOOM v3 native source tests, with an optional fresh Scala Chisel oracle."""

import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = ROOT / ".tools/upstream"
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import boom3


def compare(work):
    # This test is the only path here that depends on the Scala/JVM reference.
    sys.path.insert(0, str(ROOT / "cold"))
    import prepare

    oracle = work / "scala"
    oracle.mkdir()
    classes = oracle / "classes"
    classes.mkdir()
    java = (prepare.GEN / "java").read_text().strip()
    base = (prepare.GEN / "classpath").read_text().strip()
    jars = [prepare.MAVEN / line.split()[1] for line in (prepare.HERE / "maven.lock").read_text().splitlines()]
    plugin = next(p for p in jars if p.name.startswith("chisel-plugin_"))
    v3 = UPSTREAM / "boom/src/main/scala/v3"
    subprocess.run([java, "-Xmx6g", "-cp", prepare.classpath(jars), "scala.tools.nsc.Main",
                    "-classpath", base, f"-Xplugin:{plugin}", "-Ymacro-annotations",
                    "-language:reflectiveCalls", "-language:experimental.macros",
                    "-language:implicitConversions", "-d", classes,
                    *sorted(v3.rglob("*.scala")), work / "Design.scala"], cwd=ROOT, check=True)
    events = oracle / "events.fcb"
    subprocess.run([java, "-Xmx10g", "-cp", prepare.classpath([classes, base]),
                    "cold.Elaborate", events, "--direct"], cwd=oracle, check=True)
    assert (work / "events.fcb").read_bytes() == events.read_bytes(), "v3 differs before CIRCT"
    subprocess.run([boom3.TOOLS / "direct", events, "fast"], cwd=oracle, check=True)
    files = (oracle / "filelist.f").read_text().splitlines()
    assert files == (work / "filelist.f").read_text().splitlines()
    changed = [f for f in files if (oracle / f).read_bytes() != (work / f).read_bytes()]
    assert not changed, f"v3 differs from Scala in {changed}"
    print(f"BOOM v3 matched the complete Scala event stream and all {len(files)} RTL files")


def check(root, oracle):
    out, work = root / "out", root / "work"
    b = boom3.build("boom3", work, out, count=64)
    assert b["shortName"] == "a32d128s4k4z4c" and b["endSourceId"] == 9
    assert b["hartIdBits"] == 10 and b["resetVectorBits"] == 32 and b["interrupts"] == [1, 2, 1, 1]
    assert len(b["edges"]) == 10 and all(e["minLatency"] == 1 for e in b["edges"])
    report = json.loads((out / "boom3.json").read_text())
    config = report["design"]["config"]
    assert [t["tileParams"]["tileId"] for t in config["tiles"]] == list(range(64))
    core = config["tiles"][0]["tileParams"]["core"]
    assert core["decodeWidth"] == 3 and core["numRobEntries"] == 96
    assert [q["iqType"] for q in core["issueParams"]] == [2, 1, 4]
    generated = set(report["generatedClasses"])
    assert {"BoomTile", "ForwardingAgeLogic", "AMOALU", "ITLB", "NBDTLB", "PTW",
            "FPToInt", "ComposedBranchPredictorBank", "BoomRAS", "BranchDecode",
            "FetchBuffer", "CSRFile", "BasicDispatcher", "BoomProbeUnit",
            "BoomWritebackUnit", "BoomIOMSHR", "RenameStage", "PredRenameStage",
            "RenameBusyTable", "RenameMapTable", "RenameFreeList", "Mul54",
            "DivSqrtRecF64ToRaw_mulAddZ31", "BranchKillableQueue_Variant5",
            "RegisterFileSynthesizable", "RegisterFileSynthesizable_Variant2",
            "RegisterFileSynthesizable_Variant3", "TageTable_Variant6", "BranchPredictor", "PipelinedMultiplier"} <= generated
    ported = {p.stem for p in boom3.HERE.glob("*.nch")} - {"Bundles", "Main"}
    assert not generated & ported and ported == set(report["portedClasses"])
    assert report["portedClassCount"] == len(ported) and len(ported | generated) == 173
    if oracle:
        compare(work)

    sources = root / "sources"
    sources.mkdir()
    for library in ("rocket-chip", "hardfloat", "chisel"):
        (sources / library).symlink_to(UPSTREAM / library)
    v3 = Path("boom/src/main/scala/v3")
    tree = shutil.copytree(UPSTREAM / v3, sources / v3)
    ras = tree / "ifu/bpd/ras.scala"
    ras.write_text(ras.read_text().replace("ras(io.read_idx)", "ras(io.write_idx)"))
    tage = tree / "ifu/bpd/tage.scala"
    tage.write_text(tage.read_text().replace("uBitPeriod: Int = 2048", "uBitPeriod: Int = 4096"))
    mshrs = tree / "lsu/mshrs.scala"
    mshrs.write_text(mshrs.read_text().replace("u => u.uses_ldq", "u => u.uses_stq", 1))
    regfile = tree / "exu/register-read/regfile.scala"
    regfile.write_text(regfile.read_text().replace(
        "x.bits.addr === read_addrs(i)", "x.bits.addr =/= read_addrs(i)"))
    alternative = root / "alternative"
    alternative.mkdir()
    events = alternative / "events.fcb"
    cmd = [boom3.TOOLS / "chisel", "--system-tile", sources, work / "Design.scala",
           boom3.HERE / "large.json", alternative / "report.json", events, "64"]
    subprocess.run(cmd, check=True)
    assert (work / "events.fcb").read_bytes() != events.read_bytes()
    subprocess.run([boom3.TOOLS / "direct", events, "fast"], cwd=alternative, check=True)
    for file in ("BoomRAS.sv", "BranchKillableQueue.sv", "TageTable.sv", "TageTable_5.sv",
                 "RegisterFileSynthesizable_1.sv"):
        assert (work / file).read_bytes() != (alternative / file).read_bytes(), file

    dcache = tree / "lsu/dcache.scala"
    dcache.write_text(dcache.read_text().replace("cfg.nMSHRs + 1", "cfg.nMSHRs + 2"))
    result = subprocess.run(cmd, capture_output=True, text=True)
    assert result.returncode and "incompatible" in result.stderr, result.stderr
    print("BOOM v3 passed the source mutation and Diplomacy tests")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", action="store_true", help="also compile the pinned Scala generator")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), parser.parse_args().oracle)
