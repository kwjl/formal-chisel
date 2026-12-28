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
    assert {"BoomMSHR", "BoomMSHRFile", "FAMicroBTBBranchPredictorBank",
            "ICache", "TageBranchPredictorBank", "BIMBranchPredictorBank", "BTBBranchPredictorBank",
            "FetchTargetQueue", "DecodeUnit", "FPU", "FPUUnit", "FPUExeUnit",
            "FpPipeline", "FMADecoder", "UOPCodeFDivDecoder", "UOPCodeFPUDecoder",
            "FDivSqrtUnit", "IntToFPUnit", "MemAddrCalcUnit", "PipelinedMulUnit",
            "DivUnit"} <= generated
    for family, n in {"IssueSlot": 2, "IssueUnitCollapsing": 3, "RegisterRead": 2,
                      "RegisterReadDecode": 5, "ALUUnit": 3, "ALUExeUnit": 4}.items():
        assert family in generated
        assert all(f"{family}_Variant{i}" in generated for i in range(2, n + 1))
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
    # Change expressions in the original generators, including a host-side
    # execution-unit selection, a table row and the FTQ read loop.
    edits = [
        ("ifu/bpd/faubtb.scala", "entry_meta.ctr(1)", "entry_meta.ctr(0)"),
        ("lsu/mshrs.scala", "io.idx.valid := state =/= s_invalid", "io.idx.valid := state === s_invalid"),
        ("lsu/mshrs.scala", "def lb_addr = Cat(id, offset)", "def lb_addr = Cat(offset, id)"),
        ("ifu/icache.scala", "Mux(s2_bankid,", "Mux(!s2_bankid,"),
        ("ifu/bpd/tage.scala", "ctr === 3.U || ctr === 4.U", "ctr === 2.U || ctr === 4.U"),
        ("ifu/bpd/bim.scala", "Seq.fill(bankWidth) { 2.U }", "Seq.fill(bankWidth) { 1.U }"),
        ("ifu/bpd/btb.scala", "extendedNSets: Int = 128", "extendedNSets: Int = 64"),
        ("exu/execution-units/execution-units.scala", "hasCSR         = is_nth(1)",
         "hasCSR         = is_nth(0)"),
        ("exu/execution-units/fpu.scala", 'BitPat(uopFSUB_S)   -> List(BitPat("b01"))',
         'BitPat(uopFSUB_S)   -> List(BitPat("b00"))'),
        ("exu/issue-units/issue-slot.scala", "val p1    = RegInit(false.B)",
         "val p1    = RegInit(true.B)"),
        ("exu/execution-units/functional-unit.scala", "val br_eq  = (rs1 === rs2)",
         "val br_eq  = (rs1 =/= rs2)"),
        ("ifu/fetch-target-queue.scala", "val next_idx = WrapInc(idx, num_entries)",
         "val next_idx = WrapInc(enq_ptr, num_entries)"),
    ]
    for path, old, new in edits:
        source = tree / path
        current = source.read_text()
        assert current.count(old) == 1, path
        source.write_text(current.replace(old, new))
    alternative = root / "alternative"
    alternative.mkdir()
    events = alternative / "events.fcb"
    cmd = [boom3.TOOLS / "chisel", "--system-tile", sources, work / "Design.scala",
           boom3.HERE / "large.json", alternative / "report.json", events, "64"]
    subprocess.run(cmd, check=True)
    assert (work / "events.fcb").read_bytes() != events.read_bytes()
    subprocess.run([boom3.TOOLS / "direct", events, "fast"], cwd=alternative, check=True)
    for file in ("BoomRAS.sv", "BranchKillableQueue.sv", "TageTable.sv", "TageTable_5.sv",
                 "RegisterFileSynthesizable_1.sv", "ALUExeUnit_2.sv", "ALUExeUnit_1.sv",
                 "FMADecoder.sv", "ALUUnit.sv", "IssueSlot.sv", "IssueSlot_24.sv",
                 "BoomMSHR.sv", "BoomMSHRFile.sv", "FAMicroBTBBranchPredictorBank.sv",
                 "ICache.sv", "TageBranchPredictorBank.sv", "FetchTargetQueue.sv",
                 "BIMBranchPredictorBank.sv", "BTBBranchPredictorBank.sv"):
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
