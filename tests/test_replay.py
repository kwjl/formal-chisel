"""Cross-check the generic CIRCT replay instructions against symbolic Lean."""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
TRANSLATOR = ROOT / ".tools/cold/circt-lean"
LEAN = ROOT / ".tools/sail/lean/bin/lean"

SOURCE = """module Top(input clk, reset, input [3:0] a,b, input [2:0] pos, output [63:0] y);
  reg [3:0] ram [0:4];
  reg [3:0] q;
  always @(posedge clk) begin
    if (reset) q <= 4'hc; else if (b[0]) q <= a;
    ram[pos] <= q;
  end
  assign y = {a+b, a-b, a*b, a>>b, $signed(a)>>>b, a<<b,
              a^b, a|b, a&b, {2{a[3:2]}}, ^b, (a==b), (a!=b), (a<b), (a>=b),
              ($signed(a)>$signed(b)), ($signed(a)<=$signed(b)), q, ram[pos]};
endmodule"""

CHECKS = r"""
open RTLReplay
-- All 4,096 input combinations, including shifts beyond the data width
-- and out-of-bounds RAM addresses. Compare outputs AND next state.
def checkTransition : Bool := Id.run do
  let some program := decode #[4,4,3,1] #[64] "4 20" @CODE@ | return false
  for i in [:4096] do
    let a := i % 16
    let b := i / 16 % 16
    let pos := i / 256 % 8
    let reset := i / 2048
    let (y, q, ram) := symbolic (BitVec.ofNat 4 a) (BitVec.ofNat 4 b)
      (BitVec.ofNat 3 pos) (BitVec.ofNat 1 reset) 13 0xabcde
    let result := step program #[13, 0xabcde] #[a,b,pos,reset]
    if result != (#[y.toNat], #[q.toNat, ram.toNat]) then return false
  return true

example : checkTransition = true := by native_decide

-- Direct pin, forward operand, wrong result width, invalid opcode and
-- invalid register address in the result list, respectively.
#guard (decode #[1] #[1] "" "outputs\n0\n").isSome
#guard (decode #[1] #[1] "" "1 1 0 1 0\noutputs\n1\n").isNone
#guard (decode #[1] #[2] "" "outputs\n0\n").isNone
#guard (decode #[1] #[1] "" "99 1 0 0 0\noutputs\n1\n").isNone
#guard (decode #[1] #[1] "1" "outputs\n0 2\n").isNone
"""


def translate(source, *flags):
    return subprocess.run([TRANSLATOR, "--transition", *flags, "Top", "symbolic", "-"],
                          input=source, text=True, capture_output=True, timeout=30)


class ReplayTest(unittest.TestCase):
    def test_deep_selector_and_cycle(self):
        # The shared interrupt and MMIO mux trees exceed the old depth limit.
        source = """module Top(input clock, input [2047:0] s, input [7:0] a, b, output [7:0] y);
  reg [7:0] q;
  always @(posedge clock) q <= a;
  wire [7:0] v0;
"""
        source += "".join(f"  wire [7:0] v{i+1} = s[{i}] ? 8'd{i%256} : v{i};\n" for i in range(2048))
        source += "  assign v0 = q; assign y = v2048 ^ b; endmodule"
        graph = translate(source, "--signature", "--replay")
        self.assertEqual(graph.returncode, 0, graph.stderr)
        self.assertEqual(sum(row.startswith("11 ") for row in graph.stdout.splitlines()), 2048)
        cycle = translate(source.replace("v0 = q", "v0 = v2048 ^ q"), "--signature", "--replay")
        self.assertNotEqual(cycle.returncode, 0)
        self.assertIn("cyclic combinational graph", cycle.stderr)

    def test_transition(self):
        graph = translate(SOURCE, "--signature", "--replay")
        symbolic = translate(SOURCE, "--signature")
        for proc in (graph, symbolic):
            self.assertEqual(proc.returncode, 0, proc.stderr)
        signature, code = graph.stdout.split("\n", 1)
        expected, body = symbolic.stdout.split("\n", 1)
        self.assertEqual(json.loads(signature), json.loads(expected))
        with tempfile.TemporaryDirectory() as tmp:
            test = Path(tmp) / "Check.lean"
            evaluator = (ROOT / "formal/RTLReplay.lean").read_text()
            test.write_text(evaluator + "\n" + body + CHECKS.replace("@CODE@", json.dumps(code)))
            subprocess.run([LEAN, "-DwarningAsError=true", test], check=True, timeout=60)

    def test_reject(self):
        no_signature = translate(SOURCE, "--replay")
        self.assertNotEqual(no_signature.returncode, 0)
        self.assertIn("--signature", no_signature.stderr)
        two_clocks = SOURCE.replace("input clk,", "input clk, other,").replace(
            "ram[pos] <= q;", "end always @(posedge other) begin ram[pos] <= q;")
        for bad, reason in ((two_clocks, "clock"), (SOURCE.replace("a*b", "a/b"), "comb.divu")):
            with self.subTest(reason=reason):
                graph = translate(bad, "--signature", "--replay")
                self.assertNotEqual(graph.returncode, 0)
                self.assertIn(reason, graph.stderr)


if __name__ == "__main__":
    unittest.main()
