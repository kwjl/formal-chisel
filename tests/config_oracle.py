#!/usr/bin/env python3
"""Compare native CDE parameters to the actual pinned Scala generators."""

import itertools
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold"))
import prepare

FC = ROOT / "target/release/fc"
DESIGN = ROOT / "cold/src/main/scala/Elaborate.scala"


def boundary(path):
    report = json.loads(subprocess.check_output([FC, "config", "--design", path]))["boundary"]
    report["ids"] = sorted(
        edge["sourceOffset"] + local
        for edge in report["edges"]
        if edge["sink"] == "tlMasterXbar.node"
        for local in range(edge["endSourceId"])
    )
    return report


def compare(path, expected, actual):
    if type(expected) is type(actual):
        if isinstance(expected, dict):
            return sum(compare(f"{path}.{k}", v, actual.get(k)) for k, v in expected.items())
        if isinstance(expected, list) and len(expected) == len(actual):
            return sum(compare(f"{path}[{i}]", v, actual[i]) for i, v in enumerate(expected))
        if not isinstance(expected, list) and expected == actual:
            return 1
    raise SystemExit(f"{path}: Scala {str(expected)[:100]}, native {str(actual)[:100]}")


def compare_lanes(work, files):
    # Three four-bit lanes allow an exhaustive combinational comparison.
    bench = work / "test.sv"
    bench.write_text("""module test;
  reg [11:0] in;
  wire [3:0] result;
  RotatingXor dut(.clock(1'b0), .reset(1'b0), .io_in_0(in[3:0]),
                  .io_in_1(in[7:4]), .io_in_2(in[11:8]), .io_out(result));
  integer i;
  initial for (i=0; i<4096; i=i+1) begin
    in = i; #1; $display("%h", result);
  end
endmodule
""")
    out = work / "reference"
    out.mkdir()
    subprocess.run([ROOT / ".tools/cold/direct", work / "lanes.fcb", "icarus"], cwd=out, check=True)
    subprocess.run(
        [
            FC,
            "module",
            "--class",
            "RotatingXor",
            "--param",
            "n=3",
            "--param",
            "width=4",
            "--out",
            work,
            *files,
        ],
        check=True,
    )

    def trace(rtl):
        subprocess.run(["iverilog", "-g2012", "-s", "test", "-o", work / "sim", bench, *rtl], check=True)
        return subprocess.check_output(["vvp", work / "sim"], text=True).splitlines()

    oracle = trace(sorted(out.glob("*.sv")))
    observed = trace([work / "RotatingXor.sv"])
    if len(oracle) != 4096 or any(x not in "0123456789abcdef" for x in oracle) or oracle != observed:
        raise SystemExit("RotatingXor differs from Scala Chisel")
    print("PASS: multi-file generator matches Scala Chisel over all 4096 input combinations")


def main():
    java = (prepare.GEN / "java").read_text().strip()
    cp = (prepare.GEN / "classpath").read_text().strip()
    jars = prepare.classpath(
        prepare.MAVEN / row.split()[1] for row in (prepare.HERE / "maven.lock").read_text().splitlines()
    )
    plugin = next(j for j in jars.split(os.pathsep) if Path(j).name.startswith("chisel-plugin_"))
    files = [ROOT / "examples/Lane.scala", ROOT / "examples/RotatingXor.scala"]
    with tempfile.TemporaryDirectory(prefix="fc-oracle-") as tmp:
        path = ROOT / "examples/RocketBoundary.scala"
        boundaries = {"boom": boundary(DESIGN), "rocket": boundary(path)}
        subprocess.run(
            [
                java,
                "-cp",
                jars,
                "scala.tools.nsc.Main",
                "-classpath",
                cp,
                f"-Xplugin:{plugin}",
                "-d",
                tmp,
                path,
                ROOT / "tests/ConfigOracle.scala",
                *files,
            ],
            check=True,
        )
        rows = subprocess.check_output(
            [java, "-cp", tmp + os.pathsep + cp, "cold.ConfigOracle", tmp], text=True
        ).splitlines()
        compare_lanes(Path(tmp), files)
        rocket_src = ROOT / ".tools/upstream/rocket-chip/src/main/scala/rocket"
        for bits in [32, 64, 128]:
            events = Path(tmp) / f"native-{bits}.fcb"
            subprocess.run(
                [
                    ROOT / ".tools/cold/chisel",
                    "--module",
                    events,
                    "AMOALU",
                    rocket_src / "AMOALU.scala",
                    rocket_src / "Consts.scala",
                    f"operandBits={bits}",
                ],
                check=True,
            )
            if events.read_bytes() != (Path(tmp) / f"scala-{bits}.fcb").read_bytes():
                raise SystemExit(f"Rocket AMOALU({bits}) differs from Scala Chisel")
        print("PASS: 32, 64 and 128-bit Rocket AMOALU circuit events match Scala Chisel")
        for width, zbb, zbs, cz in itertools.product((32, 64), (0, 1), (0, 1), (0, 1)):
            events = Path(tmp) / "alu.fcb"
            subprocess.run(
                [
                    ROOT / ".tools/cold/chisel",
                    "--module",
                    events,
                    "RocketALU",
                    rocket_src / "ALU.scala",
                    rocket_src / "Consts.scala",
                    f"xLen={width}",
                    f"useZbb={zbb}",
                    f"useZbs={zbs}",
                    f"usingConditionalZero={cz}",
                ],
                check=True,
                stdout=subprocess.DEVNULL,
            )
            flags = "-".join(str(bool(flag)).lower() for flag in (zbb, zbs, cz))
            if events.read_bytes() != (Path(tmp) / f"alu-{width}-{flags}.fcb").read_bytes():
                raise SystemExit(f"Rocket ALU RV{width} {flags} differs from Scala Chisel")
        print("PASS: Rocket integer ALU matches Scala on 16 RV32 and RV64 configurations")
    total = 0
    for line in rows:
        case = json.loads(line)
        if "design" in case:
            name = case["design"]
            compare(name, case["boundary"], boundaries.pop(name))
            continue
        expr = (
            "new Config((site, here, up) => { case MaxHartIdBits => 10 "
            "case SystemBusKey => up(SystemBusKey, site).copy(beatBytes = 16) }) ++ "
            + case["expression"]
            + " ++ new WithoutTLMonitors ++ new BaseSubsystemConfig"
        )
        native = subprocess.check_output([FC, "config", "--expression", expr])
        total += compare(expr, case["config"], json.loads(native))
    if not total or boundaries:
        raise SystemExit("Missing Scala results")
    print(f"PASS: {len(rows) - 2} configurations matched {total} fields and both Scala Diplomacy boundaries")


if __name__ == "__main__":
    main()
