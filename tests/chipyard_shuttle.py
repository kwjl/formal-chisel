#!/usr/bin/env python3
"""Build both Shuttle tiles. Optionally compare every SV byte to fresh Chisel."""

import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import shuttle


def oracle(root):
    # Use the same bridge, interrupt and manager defaults as the cold Scala
    # benchmark. Compile the original Shuttle source only for this test.
    sys.path.insert(0, str(ROOT / "cold"))
    import prepare

    driver = (ROOT / "cold/src/main/scala/Elaborate.scala").read_text()
    driver = driver.replace("boom.v4.common", "shuttle.common").replace("BoomTile", "ShuttleTile")
    driver = driver.replace("WithNLargeBooms", "WithNShuttleCores")
    driver = driver.replace("tiles.size == 64", "tiles.size == 1").replace("0 until 64", "0 until 1")
    driver = driver.replace("WithNShuttleCores(64)", 'WithNShuttleCores(1, sys.props("width").toInt)')
    path = root / "Elaborate.scala"
    path.write_text(driver)
    classes = root / "classes"
    classes.mkdir()
    tree = shuttle.source(*shuttle.PIN) / "src/main/scala"
    java = (prepare.GEN / "java").read_text().strip()
    base = (prepare.GEN / "classpath").read_text().strip()
    jars = [prepare.MAVEN / line.split()[1] for line in (prepare.HERE / "maven.lock").read_text().splitlines()]
    plugin = next(p for p in jars if p.name.startswith("chisel-plugin_"))
    subprocess.run([java, "-Xmx4g", "-cp", prepare.classpath(jars), "scala.tools.nsc.Main",
                    "-classpath", base, f"-Xplugin:{plugin}", "-Ymacro-annotations",
                    "-language:reflectiveCalls", "-language:experimental.macros",
                    "-language:implicitConversions", "-d", classes,
                    *sorted(tree.rglob("*.scala")), path], cwd=ROOT, check=True)
    return [java, "-Xmx4g", "-cp", prepare.classpath([classes, base])]


def compare(work, width, java):
    golden = work / "scala"
    golden.mkdir()
    events = golden / "events.fcb"
    subprocess.run([*java, f"-Dwidth={width}", "cold.Elaborate", events, "--direct"],
                   cwd=golden, check=True)
    subprocess.run([shuttle.TOOLS / "direct", events, "fast"], cwd=golden, check=True)
    files = (golden / "filelist.f").read_text().splitlines()
    assert files == (work / "filelist.f").read_text().splitlines()
    changes = [f for f in files if (golden / f).read_bytes() != (work / f).read_bytes()]
    assert not changes, f"Shuttle-{width} differs from Scala in {changes}"
    print(f"Shuttle-{width} matched all {len(files)} files from Scala Chisel")


def check(root, kind, width, java):
    work, out = root / kind, root / (kind + "-out")
    b = shuttle.build(kind, work, out)
    assert b["shortName"] == "a32d128s4k4z4c" and b["endSourceId"] == 9
    assert b["hartIdBits"] == 10 and b["resetVectorBits"] == 32 and b["interrupts"] == [1, 2, 1, 1]
    edges = {e["source"]: e for e in b["edges"]}
    assert edges["dcache.node"]["probeBytes"] == 64 and edges["dcache.node"]["endSourceId"] == 5
    assert edges["frontend.masterNode"]["endSourceId"] == 1
    assert sorted(e["sourceOffset"] for e in b["edges"] if e["sink"] == "tlMasterXbar.node") == [0, 8]
    tile = json.loads((out / (kind + ".json")).read_text())["design"]["tile"]["tileParams"]
    assert tile["core"]["retireWidth"] == width and tile["icache"]["fetchBytes"] == 8
    rtl = (out / "ShuttleTile.sv").read_text()
    assert all(f"module {mod}(" in rtl for mod in ("ShuttleTile", "ShuttleCore", "ShuttleFetchBuffer"))
    assert f"io_deq_{width - 1}_valid" in rtl and f"io_deq_{width}_valid" not in rtl
    if java:
        compare(work, width, java)

    # Recompile after changing an ordinary upstream constructor's loop
    # bound. A regenerated fetch buffer must have a different RAM depth.
    original = (work / "shuttle").resolve()
    (work / "shuttle").unlink()
    shutil.copytree(original, work / "shuttle")
    stage = work / "shuttle/src/main/scala/ifu/FetchBuffer.scala"
    stage.write_text(stage.read_text().replace("(retireWidth * 3) + 1", "(retireWidth * 3) + 2"))
    # The nested tag banks are elaborated by the same Scala interpreter.
    # Widen their saturating stall counter and its all-ones comparison.
    tags = work / "shuttle/src/main/scala/dmem/TagArray.scala"
    tags.write_text(tags.read_text().replace("0.U(2.W)", "0.U(3.W)"))
    # All four MSHR source IDs share one upstream state machine.
    mshr = work / "shuttle/src/main/scala/dmem/MSHR.scala"
    mshr.write_text(mshr.read_text().replace("meta_hazard = RegInit(0.U(2.W))",
                                              "meta_hazard = RegInit(0.U(3.W))"))
    # A linked Bundle's rd method reads the constructor's own constants.
    op = work / "shuttle/src/main/scala/common/MicroOp.scala"
    op.write_text(op.read_text().replace("RD_MSB  = 11", "RD_MSB  = 12")
                               .replace("RD_LSB  = 7", "RD_LSB  = 8"))
    btb = work / "shuttle/src/main/scala/ifu/BTB.scala"
    btb.write_text(btb.read_text().replace("isValid := 0.U", "isValid := 1.U"))
    icache = work / "shuttle/src/main/scala/ifu/ICache.scala"
    icache.write_text(icache.read_text().replace("s2_valid && s2_hit", "s2_valid && !s2_hit"))
    tile_source = work / "shuttle/src/main/scala/common/Tile.scala"
    tile_source.write_text(tile_source.read_text().replace(
        "dcachePorts(0).req.valid := ptw.io.mem.req.valid",
        "dcachePorts(0).req.valid := !ptw.io.mem.req.valid"))
    core = work / "shuttle/src/main/scala/exu/Core.scala"
    core.write_text(core.read_text().replace("CSRs.marchid, BigInt(34)", "CSRs.marchid, BigInt(35)"))
    frontend = work / "shuttle/src/main/scala/ifu/Frontend.scala"
    frontend.write_text(frontend.read_text().replace("fetchAlign(addr) + fetchBytes.U",
                                                     "fetchAlign(addr) + (2 * fetchBytes).U"))
    # Shuttle's scalar data TLB uses one indexed requester at either width.
    dtlb = work / "shuttle/src/main/scala/dmem/TLB.scala"
    dtlb.write_text(dtlb.read_text().replace("Bits(M_SZ.W)", "Bits((M_SZ + 1).W)")
                                    .replace("io.resp(i).miss := do_refill ||",
                                             "io.resp(i).miss := !do_refill ||"))
    changed = work / "changed"
    changed.mkdir()
    cmd = [shuttle.TOOLS / "chisel", "--shuttle", work, work / "design", str(width),
           changed / "report.json", changed / "events.fcb"]
    subprocess.run(cmd, check=True)
    subprocess.run([shuttle.TOOLS / "direct", changed / "events.fcb", "fast"], cwd=changed, check=True)
    assert f"ram_{width * 3 + 1}_valid" not in (work / "ShuttleFetchBuffer.sv").read_text()
    assert f"ram_{width * 3 + 1}_valid" in (changed / "ShuttleFetchBuffer.sv").read_text()

    assert "stall_ctr != 2'h3" in (work / "L1MetadataArrayBank.sv").read_text()
    assert "stall_ctr != 3'h7" in (changed / "L1MetadataArrayBank.sv").read_text()

    for index in range(4):
        name = "ShuttleDCacheMSHR" + (f"_{index}" if index else "") + ".sv"
        assert "meta_hazard <= 2'h0" in (work / name).read_text()
        assert "meta_hazard <= 3'h0" in (changed / name).read_text()

    assert "io_out_rd_r <= io_in_bits_inst[11:7]" in (work / "ShuttleFPPipe.sv").read_text()
    assert "io_out_rd_r <= io_in_bits_inst[12:8]" in (changed / "ShuttleFPPipe.sv").read_text()

    assert "isValid <= 32'h1" not in (work / "ShuttleBTB.sv").read_text()
    assert "isValid <= 32'h1" in (changed / "ShuttleBTB.sv").read_text()

    assert "assign io_resp_valid = s2_valid & s2_hit" in (work / "ShuttleICache.sv").read_text()
    assert "assign io_resp_valid = s2_valid & ~s2_hit" in (changed / "ShuttleICache.sv").read_text()

    assert (work / "ShuttleTile.sv").read_bytes() != (changed / "ShuttleTile.sv").read_bytes()

    assert "? 64'h22" in (work / "CSRFile.sv").read_text()
    assert "? 64'h23" in (changed / "CSRFile.sv").read_text()

    assert " + 40'h8" in (work / "ShuttleFrontend.sv").read_text()
    assert " + 40'h10" in (changed / "ShuttleFrontend.sv").read_text()

    miss = "io_ptw_resp_valid | tlb_miss | multipleHits"
    assert "[4:0]  io_req_0_bits_cmd" in (work / "ShuttleDTLB.sv").read_text()
    assert "[5:0]  io_req_0_bits_cmd" in (changed / "ShuttleDTLB.sv").read_text()
    assert f"assign io_resp_0_miss = {miss}" in (work / "ShuttleDTLB.sv").read_text()
    assert f"assign io_resp_0_miss = ~{miss}" in (changed / "ShuttleDTLB.sv").read_text()

    # A changed client range must be renegotiated and rejected before the
    # remaining fixed interfaces are used. Never edit the shared source tree.
    icache = work / "shuttle/src/main/scala/ifu/ICache.scala"
    icache.write_text(icache.read_text().replace("IdRange(0, 1 +", "IdRange(0, 2 +"))
    bad = subprocess.run(cmd, stderr=subprocess.PIPE, text=True)
    assert bad.returncode and "TileLink geometry mismatch" in bad.stderr, bad.stderr
    print(f"Shuttle-{width} passed source mutation and Diplomacy checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scala", action="store_true", help="run optional fresh reference after make scala-tools")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        java = oracle(root) if args.scala else None
        for kind, width in (("shuttle", 2), ("shuttle3", 3)):
            check(root, kind, width, java)
