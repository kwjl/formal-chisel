"""Run the emitted SV for every operator against the proved module semantics."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from verify_boom_soc import ROOT, compile_module


# Every operation uses the packed unsigned ABI. Exercise a non-power-of-two
# lane size and count, an oversized shift/index, and simultaneous state updates.
SMOKE = r"""
import SVModule
open CIRCTSSA

def ops : List Node := [
  ⟨.constant,67,2^66+5,0,0⟩, ⟨.and,67,0,1,0⟩, ⟨.or,67,0,1,0⟩,
  ⟨.xor,67,0,1,0⟩, ⟨.add,67,0,1,0⟩, ⟨.sub,67,0,1,0⟩, ⟨.mul,67,0,1,0⟩,
  ⟨.shl,67,0,4,0⟩, ⟨.shru,67,0,4,0⟩, ⟨.shrs,67,0,4,0⟩,
  ⟨.concat,134,0,1,67⟩, ⟨.mux,67,2,0,1⟩, ⟨.extract,3,0,64,0⟩,
  ⟨.replicate,134,0,67,0⟩, ⟨.eq,1,0,1,67⟩, ⟨.ne,1,0,1,67⟩,
  ⟨.ult,1,0,1,67⟩, ⟨.ule,1,0,1,67⟩, ⟨.slt,1,0,1,67⟩, ⟨.sle,1,0,1,67⟩,
  ⟨.ugt,1,0,1,67⟩, ⟨.uge,1,0,1,67⟩, ⟨.sgt,1,0,1,67⟩, ⟨.sge,1,0,1,67⟩,
  ⟨.parity,1,0,0,0⟩, ⟨.arrayGet,67,3,4,0⟩, ⟨.arrayInject,201,3,4,1⟩,
  ⟨.bitcast,67,1,0,0⟩, ⟨.extract,1,5,0,0⟩]

def circuit : Graph :=
  let ins := #[67,67,1,201,127]
  let st := #[1,1]
  let outs := (ops.map Node.width).toArray
  ⟨ins, outs.push 1, st, ops, List.range' 7 ops.length ++ [6,2,5], ins ++ st ++ outs⟩

def main : IO Unit := do
  let m := SV.emit circuit
  IO.println (m.render "dut")
  IO.println "module tb; reg clk;"
  for w in m.inputs, i in [:m.inputs.size] do IO.println s!"reg [{w-1}:0] i{i};"
  for w in m.outputs, i in [:m.outputs.size] do IO.println s!"wire [{w-1}:0] o{i};"
  let big := SV.literal 131072 (2^131071 + 2^4096 + 7)
  IO.println s!"wire [131071:0] big = {big};"
  IO.println s!"wire [262143:0] rom = {SV.literal 262144 (2^262144-1)};"
  IO.println "dut d(.*); initial begin clk=0; d.n5=1; d.n6=0;"
  IO.println "#1; if(big !== ((131072'd1 << 131071) | (131072'd1 << 4096) | 131072'd7)) $fatal;"
  IO.println "if(rom !== '1) $fatal;"
  let mut st := #[1,0]
  for x in [0, 1, 2^66, 2^67-1] do
    for y in [0, 1, 2^66, 2^67-1] do
      for idx in [0, 1, 2, 3, 66, 67, 2^64, 2^126, 2^127-1] do
        let u := #[x,y,idx%2,2^200+2^68+3,idx]
        for w in m.inputs, i in [:m.inputs.size] do IO.println s!"i{i}={w}'d{u[i]!};"
        IO.println "#1;"
        let (ys, next) := m.tick st u
        for w in m.outputs, i in [:m.outputs.size] do
          IO.println s!"if(o{i} !== {w}'d{ys[i]!}) $fatal(1, \"o{i} at %t\", $time);"
        IO.println "clk=1; #1; clk=0;"
        st := next
  IO.println "end endmodule"
"""


class SVModuleTest(unittest.TestCase):
    def test_flat_module(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            for name in ("RTLReplay", "CIRCTSSA", "SVExpression", "SVModule"):
                compile_module(out, out, name, (ROOT / "formal" / f"{name}.lean").read_text())
            (out / "Smoke.lean").write_text(SMOKE)
            lean = os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean"
            with (out / "Smoke.sv").open("w") as sv:
                subprocess.run(
                    [lean, "--run", "Smoke.lean"],
                    cwd=out,
                    check=True,
                    stdout=sv,
                    env=dict(os.environ, LEAN_PATH=tmp, LEAN_ABORT_ON_PANIC="1"),
                )
            subprocess.run(["iverilog", "-g2012", "-o", "smoke", "Smoke.sv"], cwd=out, check=True)
            subprocess.run(["vvp", "smoke"], cwd=out, check=True)


if __name__ == "__main__":
    unittest.main()
