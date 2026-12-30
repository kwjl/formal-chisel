"""Whole-design transition and trace equivalence, including hostile edits."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))

import hw_equiv

import build

# Two different circuits for the same two-register transition. This tests
# lexical ABI alignment, parallel register assignment and mux priorities.
REFERENCE = """module Top(input clk, en, reset, input [7:0] x, y, output [7:0] sum, other);
  reg [7:0] a, b;
  always @(posedge clk)
    if (reset) begin
      a <= 8'h12;
      b <= 8'h34;
    end else if (en) begin
      a <= x + y;
      b <= a;
    end
  assign sum = a+b;
  assign other = b;
endmodule
"""
CANDIDATE = """module Top(input reset, clk, en, input [7:0] y,x, output [7:0] other,sum);
  reg [7:0] b,a;
  always @(posedge clk) begin
    b <= reset ? 8'h34 : (en ? a : b);
    a <= reset ? 8'h12 : (en ? y + x : a);
  end
  assign sum = b+a;
  assign other = b;
endmodule
"""
CHILD = """module Item(input clk, input [7:0] x, output logic [7:0] y);
  always @(posedge clk) y <= x;
endmodule
"""
PARENT = """module Top(input clk, input [7:0] a,b, output [7:0] x,y);
  Item left(.clk(clk),.x(a),.y(x));
  Item right(.clk(clk),.x(b),.y(y));
endmodule
"""


class HWEquivalenceTest(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.native, self.reference = self.root / "hw", self.root / "firrtl"
        for folder in (self.native, self.reference):
            folder.mkdir()
            (folder / "filelist.f").write_text("Top.sv\n")

    def prove(self, candidate, reference=REFERENCE):
        (self.native / "Top.sv").write_text(candidate)
        (self.reference / "Top.sv").write_text(reference)
        hw_equiv.prove(self.native, self.reference, "Top", self.root, build.lean)
        return (self.root / "HWEquiv.lean").read_text()

    def expect_counterexample(self, *rtl):
        run = subprocess.run

        def captured(*args, **kwargs):
            kwargs["capture_output"] = True
            return run(*args, **kwargs)

        with patch("subprocess.run", captured), self.assertRaises(subprocess.CalledProcessError) as err:
            self.prove(*rtl)
        self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)

    def test_output_support(self):
        import boom_equiv
        design = """module Top(input clock, a, output y);
          logic q;
          assign y = q;
          always @(posedge clock) q <= a;
        endmodule"""
        for directory in [self.native, self.reference]:
            (directory / "Top.sv").write_text(design)

        def compare():
            a, x, h = hw_equiv._translate(self.native, "Top", "hw", layout=True)
            b, y, r = hw_equiv._translate(self.reference, "Top", "firrtl", layout=True)
            return boom_equiv.prove_outputs(a, x, b, y, {"hw": h, "firrtl": r}, self.root, build.lean)

        proof = compare().read_text()
        self.assertIn("theorem after_one_edge", proof)
        self.assertIn("theorem trace_of_shared_reads", proof)
        # Current observations still agree. Only the next value differs.
        (self.native / "Top.sv").write_text(design.replace("<= a;", "<= ~a;"))
        run = subprocess.run
        with patch("subprocess.run", lambda *a, **kw: run(*a, **(kw | {"capture_output": True}))):
            with self.assertRaises(subprocess.CalledProcessError) as err:
                compare()
        self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)

    def test_history(self):
        proof = self.prove(CANDIDATE)
        self.assertIn('"state": [["a", 8], ["b", 8]]', proof)
        self.assertIn("theorem trace", proof)
        self.assertIn("induction xs", proof)

    def test_mutations(self):
        for before, after in (("b+a", "b^a"), ("8'h12", "8'h13"), ("en ? a", "en ? ~a")):
            with self.subTest(edit=before):
                self.expect_counterexample(CANDIDATE.replace(before, after))

    def test_hierarchy(self):
        for folder in (self.native, self.reference):
            (folder / "filelist.f").write_text("./Item.v\nTop.sv\n")
            (folder / "Item.v").write_text(CHILD)
        proof = self.prove(PARENT, PARENT)
        self.assertIn('"state": [["left.y", 8], ["right.y", 8]]', proof)
        self.expect_counterexample(PARENT.replace(".x(a)", ".x(b)"), PARENT)
        with self.assertRaisesRegex(ValueError, "signature mismatch"):
            self.prove(PARENT.replace("left", "renamed"), PARENT)
        for bad in ("../Item.v", "not_hdl.txt", "/outside.v"):
            (self.native / "filelist.f").write_text(bad + "\nTop.sv\n")
            with self.assertRaisesRegex(ValueError, "Invalid equivalence file list"):
                self.prove(PARENT, PARENT)

    def test_abi(self):
        for before, after in (("clk", "altclk"), ("input reset", "input extra, reset"),
                              ("[7:0] y,x", "[6:0] y,x"), ("other", "renamed")):
            with self.subTest(edit=before), self.assertRaisesRegex(ValueError, "signature mismatch"):
                self.prove(CANDIDATE.replace(before, after))

    def test_non_synchronous(self):
        for edge in ("negedge clk", "posedge clk or posedge reset"):
            with self.subTest(edge=edge), self.assertRaisesRegex(ValueError, "cannot translate"):
                self.prove(CANDIDATE.replace("posedge clk", edge))

    def test_extra_native_register(self):
        extra = CANDIDATE.replace("reg [7:0] b,a;", """reg [7:0] b,a,dead;
          always @(posedge clk) dead <= x ^ y;""")
        proof = self.prove(extra)
        self.assertIn('["dead", 8]', proof)
        self.assertIn("def project", proof)
        self.assertIn("trim (run hwStep q xs)", proof)
        # A native-only register must not affect an output or a surviving
        # register, even in the very first step before reset.
        self.expect_counterexample(extra.replace("other = b", "other = dead"))
        self.expect_counterexample(extra.replace("en ? a", "en ? dead"))
        with self.assertRaisesRegex(ValueError, "signature mismatch"):
            self.prove(CANDIDATE, extra)

    def test_packed_rom_order(self):
        table = """module Top(input [1:0] i, output [7:0] y);
          wire [3:0][7:0] data = '{8'hcd, 8'hab, 8'h42, 8'h17};
          assign y = data[i];
        endmodule"""
        mux = """module Top(input [1:0] i, output [7:0] y);
          assign y = i == 3 ? 8'hcd : i == 2 ? 8'hab : i == 1 ? 8'h42 : 8'h17;
        endmodule"""
        self.prove(table, mux)
        self.expect_counterexample(table.replace("8'h42", "8'h43"), mux)

    def test_odd_depth_memory(self):
        # Five three-bit rows need a five-bit offset, not ceil(log2(15)).
        # The addresses 5..7 must not alias any stored bits.
        mem = """module Top(input clk, we, input [2:0] addr, d, output [2:0] y);
          reg [2:0] data [0:4];
          always @(posedge clk) if (we) data[addr] <= d;
          assign y = data[addr];
        endmodule"""
        guarded = mem.replace("if (we)", "if (we && addr < 5)").replace(
            "y = data[addr]", "y = addr < 5 ? data[addr] : 3'b0")
        proof = self.prove(mem, guarded)
        self.assertIn("BitVec.setWidth 5 ", proof)
        self.expect_counterexample(guarded.replace("3'b0", "3'b1"), mem)
        self.expect_counterexample(mem.replace("data[addr] <=", "data[addr < 5 ? addr : 0] <="), mem)

    def test_combinational(self):
        rtl = "module Top(input [7:0] x, y, output [7:0] s); assign s = x + y; endmodule"
        self.assertIn("abbrev State := Unit", self.prove(rtl.replace("x + y", "y + x"), rtl))
        const = "module Top(output y); assign y = 1'b1; endmodule"
        self.assertIn("abbrev Inputs := Unit", self.prove(const, const))


if __name__ == "__main__":
    unittest.main()
