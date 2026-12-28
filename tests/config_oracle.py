#!/usr/bin/env python3
"""Compare native CDE parameters to the actual pinned Scala generators."""

import itertools
import json
import os
import re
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


def compare_fanin(work):
    # Compile the same standalone, parameterized design on both frontends.
    # Depth 3 exercises the explicit rollover path in the Scala Counter.
    util = ROOT / ".tools/upstream/chisel/src/chisel3/util"
    native = work / "native.fcb"
    subprocess.run(
        [
            ROOT / ".tools/cold/chisel",
            "--generate",
            native,
            "BufferedFanIn",
            ROOT / "examples/BufferedFanIn.scala",
            util / "Arbiter.scala",
            util / "Decoupled.scala",
            util / "Counter.scala",
            "n=3",
            "width=17",
            "depth=3",
        ],
        check=True,
    )
    bench = work / "fanin.sv"
    bench.write_text("""module test;
  reg clock = 0, reset = 1, take;
  reg [2:0] send;
  reg [16:0] a,b,c;
  wire [2:0] ready;
  wire valid;
  wire [16:0] data;
  BufferedFanIn dut(.clock(clock), .reset(reset),
    .io_in_0_ready(ready[0]), .io_in_0_valid(send[0]), .io_in_0_bits(a),
    .io_in_1_ready(ready[1]), .io_in_1_valid(send[1]), .io_in_1_bits(b),
    .io_in_2_ready(ready[2]), .io_in_2_valid(send[2]), .io_in_2_bits(c),
    .io_out_ready(take), .io_out_valid(valid), .io_out_bits(data));
  integer i;
  initial begin
    send = 0; take = 0;
    #2; clock=1; #2; clock=0; reset=0;
    for (i=0; i<512; i=i+1) begin
      send = (i < 8) ? 7 : (i*73) ^ (i>>2);
      take = i >= 8 && (i % 5 != 0);
      a = 17'h10000+i; b = 17'h0a000+i; c = i;
      #2; $display("%b%b%h", ready, valid, valid ? data : 17'b0);
      clock=1; #2; clock=0;
    end
  end
endmodule
""")

    def trace(events):
        out = work / events.stem
        out.mkdir()
        subprocess.run([ROOT / ".tools/cold/direct", events, "icarus"], cwd=out, check=True)
        subprocess.run(
            ["iverilog", "-g2012", "-s", "test", "-o", out / "sim", bench, *sorted(out.glob("*.sv"))],
            check=True,
        )
        return subprocess.check_output(["vvp", out / "sim"], text=True).splitlines()

    reference = trace(work / "fanInOracle.fcb")
    observed = trace(native)
    if (
        len(reference) != 512
        or reference != observed
        or not all(re.fullmatch("[01]{4}[0-9a-f]{5}", row) for row in observed)
    ):
        raise SystemExit("BufferedFanIn differs from Scala Chisel or produced undefined output")
    print("PASS: 512 cycles of Queue, Counter and Arbiter match Scala Chisel under backpressure")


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
                ROOT / "examples/BufferedFanIn.scala",
                *files,
            ],
            check=True,
        )
        rows = subprocess.check_output(
            [java, "-cp", tmp + os.pathsep + cp, "cold.ConfigOracle", tmp], text=True
        ).splitlines()
        compare_lanes(Path(tmp), files)
        compare_fanin(Path(tmp))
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
