"""Exercise the ROB command boundary, held replay, and sequential support."""

import subprocess
import unittest
from unittest.mock import patch

import test_hw_equiv
from test_hw_equiv import build, hw_equiv
from boom_equiv import Transition
import rob_trace


ROUTE = """module Execute(input v, output io_csr_resp_valid);
  assign io_csr_resp_valid = v;
endmodule
module CSR(input [11:0] io_rw_addr, input [2:0] io_rw_cmd, input enable, output stall);
  assign stall = io_rw_addr[3] & io_rw_cmd[0] & enable;
endmodule
module Rob(input clock, reset, io_csr_replay_valid, output io_empty);
  reg r;
  always @(posedge clock) r <= reset | io_csr_replay_valid;
  assign io_empty = r;
endmodule
module Core(input clock, reset, v, input [11:0] a, input [2:0] b, output e);
  wire resp, stall;
  Execute unique_exe_unit_0(v, resp);
  CSR csr(a, b, 1'b0, stall);
  Rob rob(clock, reset, stall & resp, e);
endmodule
module BoomTile(input clock, reset, v, input [11:0] a, input [2:0] b,
                output auto_trace_source_out_custom_rob_empty);
  Core core(clock, reset, v, a, b, auto_trace_source_out_custom_rob_empty);
endmodule
"""


class RobTraceTest(unittest.TestCase):
    setUp = test_hw_equiv.HWEquivalenceTest.setUp

    def wiring(self, rtl):
        pins = rob_trace._pins(rtl.encode(), "hw", True) + rob_trace._pins(ROUTE.encode(), "ref", False)
        theorem = rob_trace._TEMPLATE.read_text().split("@logic@")[1].split("\nnoncomputable def hwexc")[0]
        build.lean(self.root, "Wire.lean", "import Std.Tactic.BVDecide\n" + pins + theorem,
                   module=True, export=False)

    def test_wiring(self):
        self.wiring(ROUTE)
        run = subprocess.run
        for before, after in (("1'b0", "1'b1"), ("rob(clock, reset", "rob(clock, ~reset")):
            with self.subTest(before=before), patch(
                    "subprocess.run", lambda *a, **kw: run(*a, **(kw | {"capture_output": True}))):
                with self.assertRaises(subprocess.CalledProcessError) as err:
                    self.wiring(ROUTE.replace(before, after))
                self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)

    def model(self, *, native=False, extra=False, renamed=False):
        # Small cyclic updates with the complete packed ROB schema. The observer
        # sees only the first register, making state discovery transitive.
        folder, label = (self.native, "hw") if native else (self.reference, "ref")
        regs = [name for group in rob_trace._BANKS.values() for name in group]
        if extra:
            regs.append("forgotten")
        decls = []
        for reg in regs:
            bits = {"rob_head": 5, "rob_tail": 5, "rob_state": 2}.get(reg, 1)
            decls.append(f"reg [{bits-1}:0] {reg};")
        ports = ["reset"] + [f"p{i}" for i in range(40)]
        if renamed:
            ports[-1] = "renamed"
        widths = ["input [72:0] word"]
        if native:
            ports.append("io_csr_replay_valid")
            widths.append("input [6:0] io_csr_replay_bits_uop_rob_idx")
        command = " ^ ".join(ports) + " ^ (^word)"
        if native:
            command += " ^ (^io_csr_replay_bits_uop_rob_idx)"
        next_regs = [f"{k} <= {v};" for k, v in zip(regs, regs[1:])]
        next_regs.append(f"{regs[-1]} <= {regs[0]} ^ ({command});")
        rtl = f"""module Rob(input clock, {', '.join(ports)}, {', '.join(widths)}, output io_empty);
          {' '.join(decls)}
          always @(posedge clock) begin {' '.join(next_regs)} end
          assign io_empty = {regs[0]};
        endmodule"""
        (folder / "Top.sv").write_text(rtl)
        sig, body, _ = hw_equiv._translate(folder, "Rob", label, layout=True)
        return Transition(sig, body, label)

    def test_hierarchy(self):
        self.model()
        path = self.reference / "Top.sv"
        pins = ", ".join(["1'b0"] * 40)
        rtl = path.read_text() + f"""
module Core(input clk, reset, output e);
  wire observed;
  reg hidden;
  always @(posedge clk) hidden <= reset;
  Rob rob(clk, reset, {pins}, 73'b0, observed);
  assign e = observed;
endmodule
module BoomTile(input clock, reset, output auto_trace_source_out_custom_rob_empty);
  Core core(clock, reset, auto_trace_source_out_custom_rob_empty);
endmodule"""
        path.write_text(rtl)
        model, _, _ = rob_trace._read(self.reference, "ref")
        self.assertEqual(len(model.signature["state"]), 299)
        path.write_text(rtl.replace("assign e = observed;", "assign e = observed ^ hidden;"))
        with self.assertRaisesRegex(ValueError, "undeclared slice register"):
            rob_trace._read(self.reference, "ref")

    def test_support_and_command_pairing(self):
        native, ref = self.model(native=True), self.model()
        coords, commands = rob_trace._layout(native, ref)
        self.assertEqual(len(commands), 43)
        self.assertEqual(len(coords), 299 + 43 + 1)
        with self.assertRaisesRegex(ValueError, "state support"):
            rob_trace._layout(self.model(native=True, extra=True), ref)
        with self.assertRaisesRegex(ValueError, "command ports"):
            rob_trace._layout(native, self.model(renamed=True))


if __name__ == "__main__":
    unittest.main()
