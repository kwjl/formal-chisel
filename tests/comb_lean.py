"""Check the native hardware graph translator independently of any CPU."""

import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))

import comb_proof as hw

EDGE = """module Edge(input clk, en, reset, input [7:0] d, output logic [7:0] sum, history);
  always_ff @(posedge clk) begin
    if (reset) sum <= 0;
    else if (en) sum <= sum + d;
    history <= sum;
  end
endmodule
"""
# Exercise the raw MLIR path, including the packed table used by RocketALU.
TABLE = """module {
  hw.module @Table(in %packed : i32, in %n : i2, out lane : i8) {
    %x = hw.bitcast %packed : (i32) -> !hw.array<4xi8>
    %y = hw.array_get %x[%n] : !hw.array<4xi8>, i2
    hw.output %y : i8
  }
}
"""
REG = """module {
  hw.module @Sync(in %clk: !seq.clock, in %en: i1, in %d: i8, in %rst: i1, out y: i8) {
    %x = hw.constant 0 : i8
    %q = seq.compreg.ce %d, %clk, %en reset %rst, %x : i8
    hw.output %q : i8
  }
}
"""


def reject(reason, *args, **kwargs):
    try:
        hw.extract(*args, **kwargs)
    except ValueError as exc:
        if reason not in str(exc):
            raise
    else:
        raise AssertionError(f"unexpected translation, expected {reason}")


def tests():
    # Port order and the order of state elements are specified independently.
    ins = {"reset": 1, "en": 1, "d": 8}
    outs = {"sum": 8, "history": 8}
    state = {"history": 8, "sum": 8}
    edge = (EDGE, "Edge", ins, outs, "edge")
    table = (TABLE, "Table", {"packed": 32, "n": 2}, {"lane": 8}, "tableHW")
    reg = (REG, "Sync", {"en": 1, "d": 8, "rst": 1}, {"y": 8}, "regHW")

    def graph(_):
        return (
            hw.extract(*edge, state=state)
            + hw.extract(*table, mlir=True)
            + hw.extract(*reg, state={"q": 8}, mlir=True)
        )

    # Exercise the CLI even when the shared library was provisioned.
    with patch.object(hw, "_translate", return_value=None):
        reference = graph(0)
    with ThreadPoolExecutor(max_workers=4) as pool:
        assert all(source == reference for source in pool.map(graph, range(12)))
    reject("--transition", *edge)
    reject("interface", *edge, state={"history": 7, "sum": 8})
    reject("interface", EDGE, "Edge", ins, {"sum": 8}, "edge", state=state)
    reject("invalid Lean", EDGE, "Edge", ins, outs, "bad\nidentifier", state=state)
    reject("unexpected top", TABLE, "Wrong", *table[2:], mlir=True)
    reject(
        "power-of-two",
        TABLE.replace("i32", "i24").replace("4xi8", "3xi8"),
        "Table",
        {"packed": 24, "n": 2},
        table[3],
        "bad",
        mlir=True,
    )
    reject(
        "cyclic",
        """hw.module @Loop(in %x: i8, out y: i8) {
             %y = comb.add %z, %x : i8
             %z = comb.and %x, %y : i8
             hw.output %y : i8
           }""",
        "Loop",
        {"x": 8},
        {"y": 8},
        "cycle",
        mlir=True,
    )
    reject(
        "unsupported operation",
        "module D(input [7:0] x, y, output [7:0] z); assign z = x/y; endmodule",
        "D",
        {"x": 8, "y": 8},
        {"z": 8},
        "unsupported",
    )
    reject(
        "at most one clock",
        REG.replace("in %clk:", "in %extra: !seq.clock, in %clk:"),
        *reg[1:],
        state={"q": 8},
        mlir=True,
    )
    reject(
        "asynchronous reset",
        REG.replace(
            "seq.compreg.ce %d, %clk, %en reset", "seq.firreg %d clock %clk reset async"
        ),
        *reg[1:],
        state={"q": 8},
        mlir=True,
    )
    code = (
        "import Std\n"
        + reference
        + """
example (rst en : BitVec 1) (d h s : BitVec 8) :
    edge rst en d h s = (s,h,s,if rst = 1 then 0 else if en = 1 then s+d else s) := by
  simp only [edge, Prod.mk.injEq, true_and]
  bv_decide

example (x : BitVec 32) (n : BitVec 2) :
    tableHW x n = (x >>> (n ++ 0#3)).setWidth 8 := by
  unfold tableHW
  bv_decide

example (rst en : BitVec 1) (d q : BitVec 8) :
    regHW en d rst q = (q,if rst = 1 then 0 else if en = 1 then d else q) := by
  simp only [regHW, Prod.mk.injEq, true_and]
  bv_decide
"""
    )
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Circuit.lean"
        path.write_text(code)
        local = ROOT / ".tools/lean/bin/lean"
        lean = os.getenv("LEAN") or (str(local) if local.exists() else "lean")
        subprocess.run([lean, "-DwarningAsError=true", path], check=True, timeout=60)


if __name__ == "__main__":
    tests()
    print(
        "PASS native CIRCT-to-Lean HW graph, packed lookup and synchronous transitions"
    )
