#!/usr/bin/env python3
"""End-to-end source sensitivity tests for the native CDE / Diplomacy path."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from contextlib import contextmanager
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHISEL = ROOT / ".tools/cold/chisel"
SPEC = ROOT / "cold/meta/large.json"
DESIGN = ROOT / "cold/src/main/scala/Elaborate.scala"
DEFAULT = ROOT / ".tools/upstream"

# Check entire generator families against the independent source manifest,
# including every specialization of the queue payloads and branch pipelines.
MANIFEST = {
    line.split()[1].split("(")[0]
    for line in (ROOT / "cold/boom/LargeBoom.nch").read_text().splitlines()
    if line.startswith(("include ", "scala "))
}
FAMILIES = {
    "AMOALU",
    "BankedRF",
    "BasicDispatcher",
    "BoomDuplicatedDataArray",
    "BoomRAS",
    "BoomTile",
    "BranchKillablePipeline",
    "BranchKillableQueue",
    "BranchMaskGenerationLogic",
    "BreakpointUnit",
    "CompareRecFN",
    "ComposedBranchPredictorBank",
    "DivUnit",
    "FPUUnit",
    "ForwardingAgeLogic",
    "FullyPortedRF",
    "HellaCacheArbiter",
    "IssueSlot",
    "IssueUnitBanked",
    "IssueUnitCollapsing",
    "L1MetadataArray",
    "MaxPeriodFibonacciLFSR",
    "NullLocalBranchPredictorBank",
    "NullPrefetcher",
    "PMAChecker",
    "PartiallyPortedRF",
    "PipelinedMulUnit",
    "PipelinedMultiplier",
    "RecFNToRecFN",
    "RocketALU",
    "TLWidthWidget16",
    "plusarg_reader",
}
PREFIXES = (
    "Arbiter",
    "BundleBridgeNexus_",
    "DivSqrtRecFMToRaw_small_",
    "DivSqrtRecFM_small_",
    "FPUFMAPipe_",
    "INToRecFN_",
    "IntXbar_",
    "MulAddRecFNPipe_",
    "OptimizationBarrier_",
    "Queue1_",
    "Queue2_",
    "Queue4_",
    "RecFNToIN_",
    "RoundRawFNToRecFN_",
    "TLBuffer_",
    "TLXbar_",
)
GENERATED = {name for name in MANIFEST if name.split("_Variant")[0] in FAMILIES or name.startswith(PREFIXES)}


def check(ok, why):
    if not ok:
        raise SystemExit(why)


@contextmanager
def edit(file, before, after):
    original = file.read_text()
    check(before in original, f"Missing mutation point in {file.name}: {before}")
    file.write_text(original.replace(before, after, 1))
    try:
        yield
    finally:
        file.write_text(original)


def test(path, work):
    check(len(MANIFEST) == 192 and len(GENERATED) == 119, "Unexpected generator inventory")
    # Never edit the user's source tree, the pinned reference or the original port.
    src = work / "sources"
    for component in ("boom", "rocket-chip", "hardfloat"):
        subdir = "hardfloat/src" if component == "hardfloat" else "src"
        shutil.copytree(path / component / subdir, src / component / subdir)
    design = work / DESIGN.name
    shutil.copy2(DESIGN, design)
    mixins = src / "boom/src/main/scala/v4/common/config-mixins.scala"
    amo = src / "rocket-chip/src/main/scala/rocket/AMOALU.scala"
    port = work / "port"
    shutil.copytree(ROOT / "cold/boom", port)
    report = work / "generated.json"
    fcb = work / "tile.fcb"
    denied = work / "forbidden"
    for name in ("java", "javac", "native-image", "scala", "scalac", "sbt"):
        exe = work / name
        exe.write_text('#!/bin/sh\necho "$0" >> "$FORBIDDEN"\nexit 97\n')
        exe.chmod(0o700)
    env = dict(
        os.environ,
        JAVA_HOME=str(work / "absent"),
        CLASSPATH="",
        JDK_JAVA_OPTIONS="--fc-forbid-jvm",
        PATH=str(work),
        FORBIDDEN=str(denied),
    )

    def run(*argv, reject=False):
        result = subprocess.run(
            [CHISEL, *argv], cwd=work, env=env, text=True, capture_output=True, check=False
        )
        check(not denied.exists(), "Native compiler tried to launch Java or Scala")
        if reject:
            check(
                result.returncode == 1 and "native Chisel:" in result.stderr,
                f"Expected source rejection: {argv}: {result.stderr}",
            )
        else:
            check(result.returncode == 0, f"{argv} failed: {result.stderr}")
        return result.stdout

    def inspect():
        return json.loads(run("--inspect", src, design))

    def hybrid(reject=False):
        fcb.unlink(missing_ok=True)
        report.unlink(missing_ok=True)
        run("--hybrid", src, design, port, SPEC, report, fcb, reject=reject)
        if reject:
            check(not fcb.exists(), "Failed build left a usable circuit")
            return None
        data = json.loads(report.read_text())
        check(
            data["frontend"] == "hybrid" and sorted(data["generatedClasses"]) == sorted(GENERATED),
            "Incorrect source-generated class set",
        )
        check(
            data["portedClassCount"] == 73 and sorted(data["portedClasses"]) == sorted(MANIFEST - GENERATED),
            "Incorrect set of linked classes",
        )
        return hashlib.sha256(fcb.read_bytes()).digest(), data["design"]

    combo = json.loads(run("--config", src, "new WithNLargeBooms(2) ++ new WithNBigCores(3)"))
    check(
        [t["tileParams"]["tileId"] for t in combo["tiles"]] == [3, 4, 0, 1, 2],
        "CDE failed to compose heterogeneous fragments",
    )
    run("--config", src, "new NonExistentFragment(2)", reject=True)

    upstream = inspect()
    check(upstream["config"]["numTiles"] == 64, "Incorrect benchmark tile count")
    boundary = upstream["boundary"]
    check(
        boundary["endSourceId"] == 9
        and boundary["shortName"] == "a32d128s4k4z4c"
        and boundary["interrupts"] == [1, 2, 1, 1],
        "Unexpected BOOM negotiation",
    )
    shutil.copy2(ROOT / "examples/RocketBoundary.scala", design)
    rocket = inspect()
    check(
        rocket["config"]["tiles"][0]["type"] == "RocketTileAttachParams"
        and rocket["boundary"]["endSourceId"] == 3
        and rocket["boundary"]["sourceBits"] == 2,
        "Rocket port negotiation did not reflect the new client set",
    )
    hybrid(reject=True)
    shutil.copy2(DESIGN, design)

    run(port, fcb)
    baseline = hashlib.sha256(fcb.read_bytes()).digest()
    # If any claimed generator falls back to a port file the next build must fail.
    for name in GENERATED:
        suffix = ".scala" if name in {"ForwardingAgeLogic", "BoomRAS"} else ".nch"
        (port / (name + suffix)).unlink()
    digest, actual = hybrid()
    check(actual == upstream and digest == baseline, "Native upstream generators changed the baseline")

    with edit(mixins, "numRobEntries = 96", "numRobEntries = 112"):
        check(
            inspect()["config"]["tiles"][0]["tileParams"]["core"]["numRobEntries"] == 112,
            "Ignored a BOOM configuration edit",
        )
        hybrid(reject=True)
    with edit(design, "IntSourcePortSimple(num = 2)", "IntSourcePortSimple(num = 3)"):
        check(inspect()["boundary"]["interruptBits"] == 6, "Ignored a Diplomacy edit")
        hybrid(reject=True)
    with edit(mixins, "bim.io.resp_in(0)   := ubtb.io.resp", "bim.io.resp_in(0)   := resp_in"):
        changed, graph = hybrid()
        predictor = graph["config"]["tiles"][0]["tileParams"]["core"]["branchPredictor"]
        check(
            changed != digest and predictor["connections"][1]["src"] == "resp_in",
            "Predictor wiring edit did not reach the hardware",
        )
    rocket = src / "rocket-chip/src/main/scala"
    with edit(
        src / "boom/src/main/scala/v4/lsu/prefetcher.scala",
        "io.prefetch.valid := false.B",
        "io.prefetch.valid := true.B",
    ):
        check(hybrid()[0] != digest, "BOOM prefetcher assignment was ignored")
    with edit(rocket / "rocket/ALU.scala", "def FN_ADD  = 0.U", "def FN_ADD  = 1.U"):
        # FN_MUL aliases FN_ADD, so this would create a duplicate decode key.
        hybrid(reject=True)
    with edit(rocket / "rocket/ALU.scala", "io.in1 ^ in2_inv", "io.in1 & in2_inv"):
        check(hybrid()[0] != digest, "Rocket integer ALU edit was ignored")
    with edit(
        src / "hardfloat/hardfloat/src/main/scala/CompareRecFN.scala",
        "io.lt := ordered && ordered_lt",
        "io.lt := ordered || ordered_lt",
    ):
        check(hybrid()[0] != digest, "HardFloat comparison edit was ignored")
    hf = src / "hardfloat/hardfloat/src/main/scala"
    with edit(
        hf / "DivSqrtRecFN_small.scala",
        "new DivSqrtRawFN_small(expWidth, sigWidth, options)",
        "new DivSqrtRawFN_small(expWidth, sigWidth, 16)",
    ):
        hybrid(reject=True)
    with edit(hf / "RecFNToIN.scala", "rawIn.isNaN || rawIn.isInf", "rawIn.isNaN && rawIn.isInf"):
        check(hybrid()[0] != digest, "HardFloat integer conversion edit was ignored")
    with edit(rocket / "tile/FPU.scala", "fma.io.b := in.in2", "fma.io.b := in.in1"):
        check(hybrid()[0] != digest, "Floating-point multiply-add operand edit was ignored")
    with edit(rocket / "tilelink/Buffer.scala", "in.b.valid := false.B", "in.b.valid := true.B"):
        check(hybrid()[0] != digest, "Uncached tie-off changes did not reach the buffer")
    with edit(rocket / "tilelink/Bundles.scala", "val aWidth = 2", "val aWidth = 4"):
        hybrid(reject=True)
    with edit(
        rocket / "diplomacy/Parameters.scala",
        "val default = BufferParams(2)",
        "val default = BufferParams(4)",
    ):
        hybrid(reject=True)
    with edit(amo, "val add = io.cmd === M_XA_ADD", "val add = io.cmd === M_XA_XOR"):
        changed, graph = hybrid()
        check(changed != digest and graph == upstream, "Rocket AMO edit did not reach the hardware")
    with edit(design, "manager := boundary :=* tile.masterNode", "manager := unknown :=* tile.masterNode"):
        run("--inspect", src, design, reject=True)
        hybrid(reject=True)
    check(hybrid()[0] == digest, "Restoring sources should restore the original hardware")

    # Isolate the second obligation. Successful hart verification alone must
    # never publish a hybrid build when the crossbar proof fails.
    lean = work / "reject-crossbar"
    lean.write_text(
        '#!/bin/sh\ncase "$2" in\n'
        "  */HartId.lean) exit 0 ;;\n"
        '  */Diplomacy.lean) echo "rejecting crossbar proof" >&2 ;;\n'
        "esac\nexit 1\n"
    )
    lean.chmod(0o700)
    output = work / "rejected"
    result = subprocess.run(
        [ROOT / "target/release/fc", "cold", "--frontend", "hybrid", "--upstream", src, "--out", output],
        cwd=ROOT,
        env=dict(os.environ, LEAN=str(lean)),
        capture_output=True,
        check=False,
    )
    check(
        result.returncode != 0 and b"rejecting crossbar proof" in result.stderr and not output.exists(),
        "Failed crossbar proof must prevent publication",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path, nargs="?", default=DEFAULT)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="fc-meta-") as tmp:
        test(args.sources.resolve(), Path(tmp))
    print(
        f"PASS: CDE, BOOM and Rocket negotiation, {len(GENERATED)} generated classes, "
        "source mutations and rejected configurations"
    )


if __name__ == "__main__":
    main()
