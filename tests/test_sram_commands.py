"""Check SRAM command packets against the wires of a small CIRCT hierarchy."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from test_boom_sram import RAM, build, transform
import boom_equiv
import boom_sram_controller as controller
from comb_proof import TRANSLATOR
import state_layout


LEAF = transform(RAM, "Mask", {"Mask"})
TOP = """
module Top(input clock, reset, input [2:0] row, input [1:0] mask,
           input [7:0] data, output [7:0] a, b);
  Mask first (.W0_clk(clock), .fcClear(reset), .W0_addr(row),
              .W0_mask(mask), .W0_data(data ^ 8'h5a), .R0_addr(row), .R0_data(a));
  Mask second (.W0_clk(clock), .fcClear(reset), .W0_addr(~row),
               .W0_mask({mask[0], mask[1]}), .W0_data(data), .R0_addr(row), .R0_data(b));
endmodule
"""
FIELDS = ["first.Memory", "second.Memory"]


def imported(top=TOP, name="hw", leaf=LEAF):
    sources = {"Mask.sv": leaf.encode(), "Top.sv": top.encode()}
    result = subprocess.run(
        [TRANSLATOR, "--transition", "--signature", "--state-layout", "--memory-inputs",
         "Top", name, "-"], input=leaf + top, text=True, capture_output=True, check=True)
    header, body = result.stdout.split("\n", 1)
    return boom_equiv.Transition(json.loads(header), body, name), sources


def projected(name, bits):
    # In the native version only the high half of each byte is observed.
    # The narrowed version removes the unused bits before the write.
    leaf = f"""module Mask(
  input clock, en, input [2:0] row, input [{bits-1}:0] data, output [{bits-1}:0] out
);
  var logic [{bits-1}:0] Memory[0:6];
  always @(posedge clock) begin
    if (en)
      Memory[row] <= data;
  end // always @(posedge)
  assign out = 1'b1 ? Memory[row] : {bits}'bx;
endmodule

"""
    write = "data ^ 8'h0f" if bits == 8 else "data[7:4]"
    top = f"""
module Top(input clock, reset, en, input [2:0] row, input [7:0] data, output [3:0] out);
  wire [{bits-1}:0] read;
  Mask first (.clock(clock), .fcClear(reset), .row(row), .en(en),
              .data({write}), .out(read));
  assign out = read[{bits-1}:{bits-4}];
endmodule
"""
    return imported(top, name, transform(leaf, "Mask", {"Mask"}))


def miter(top):
    native, left = imported()
    reference, right = imported(top, "firrtl")
    mapping = state_layout.plan(native.signature, reference.signature)
    controller.connect(native, reference, mapping, (left, right))
    return boom_equiv.miter(native, reference, mapping, FIELDS, state=True)


def check_lean(code, *, decode=False):
    with tempfile.TemporaryDirectory() as d, patch.dict(os.environ, FC_LEAN_MODULES="1"):
        if decode:
            # Keep the decoder executable for native_decide with this SDK.
            formal = build.ROOT / "formal"
            model = (formal / "BoomSRAM.lean").read_text()
            decoder = (formal / "BoomSRAMController.lean").read_text()
            code = model + decoder.removeprefix("import BoomSRAM\n") + code
        else:
            code = "import Std.Tactic.BVDecide\n" + code
        build.lean(Path(d), "CheckCommands.lean", code, module=True, export=False)


class CommandTest(unittest.TestCase):
    def test_repacked_store_projects_exactly_once(self):
        native, left = projected("hw", 8)
        reference, right = projected("firrtl", 4)
        mapping = state_layout.plan(native.signature, reference.signature)
        self.assertEqual(mapping["memories"]["first.Memory"]["fields"], [(4, 0, 4)])
        controller.connect(native, reference, mapping, (left, right))
        body, ports = boom_equiv.miter(native, reference, mapping, ["first.Memory"], state=True)
        args = " ".join(name for _, name, _ in ports)
        check_lean(body + f"""
example (row : BitVec 3) (data : BitVec 8) (en reset : BitVec 1) :
    hw {args} = (bif (en.getLsbD 0 && !reset.getLsbD 0) then
                    0#20 ++ data.extractLsb' 4 4 ++ row ++ 1#1 else 0) := by
  dsimp only [hw]
  bv_decide
""")

    def test_actual_instance_packets(self):
        # Pin the packet ABI independently of the generated equality theorem.
        # Each slot contains two 8-bit commands padded to the 7x8 array size.
        body, ports = miter(TOP.replace("data ^ 8'h5a", "~data ^ 8'ha5"))
        self.assertCountEqual(ports, [("inputs", "data", 8), ("inputs", "mask", 2),
                                      ("inputs", "row", 3), ("inputs", "reset", 1)])
        args = " ".join(name for _, name, _ in ports)
        sample = dict(data=0x30, row=3, mask=1, reset=0)
        values = " ".join(str(sample[n]) for _, n, _ in ports)
        check_lean(body + f"""
def lane (en : Bool) (row : BitVec 3) (value : BitVec 4) : BitVec 8 :=
  bif en then value ++ row ++ 1#1 else 0
example (row : BitVec 3) (data : BitVec 8) (mask : BitVec 2) (reset : BitVec 1) :
    hw {args} =
    bif reset.getLsbD 0 then 0 else
      0#40 ++ lane (mask.getLsbD 1) row (data.extractLsb' 4 4 ^^^ 5#4) ++
              lane (mask.getLsbD 0) row (data.extractLsb' 0 4 ^^^ 10#4) ++
      0#40 ++ lane (mask.getLsbD 0) (~~~row) (data.extractLsb' 4 4) ++
              lane (mask.getLsbD 1) (~~~row) (data.extractLsb' 0 4) := by
  dsimp only [hw, lane]
  bv_decide

-- Apply the real controller decoder to both slots. In each case only the
-- selected nibble appears, even though both payloads started at all ones.
open BoomSRAM
def shape : Shape := ⟨7, 3, 2, 4, [0, 1]⟩
def stale : Physical := ⟨fun _ _ _ => true, fun _ _ => false⟩
def visible (p : BitVec 56) :=
  shape.pack (image (shape.advance stale false p.toNat stale.data))
example : visible (BitVec.extractLsb' 56 56 (hw {values})) = 0x0a000000 := by
  rw [show BitVec.extractLsb' 56 56 (hw {values}) = 0xa7 by decide]
  native_decide
example : visible (BitVec.extractLsb' 0 56 (hw {values})) = 0x00300000 := by
  rw [show BitVec.extractLsb' 0 56 (hw {values}) = 0x3900 by decide]
  native_decide
""", decode=True)

    def test_wrong_connections_diverge(self):
        # Change the parent connections only. Both leaf definitions still
        # match the certificate. Lean must see the changed wire in the packet.
        for old, new in [("8'h5a", "8'h5b"), ("W0_mask(mask)", "W0_mask(~mask)")]:
            with self.subTest(change=new):
                body, ports = miter(TOP.replace(old, new))
                defs = body.split("theorem equal")[0]
                sample = dict(data=0, row=3, mask=1, reset=0)
                args = " ".join(str(sample[n]) for _, n, _ in ports)
                check_lean(defs + f"example : hw {args} ≠ firrtl {args} := by decide\n")

    def test_require_complete_unique_inputs_and_direct_reset(self):
        model, sources = imported()
        pins = model.signature["memory_inputs"]
        for bad, reason in [(pins + pins[:1], "ambiguous"),
                            ([p for p in pins if p[0] != "first."], "incomplete")]:
            with self.subTest(reason=reason), patch.dict(model.signature, memory_inputs=bad):
                with self.assertRaisesRegex(ValueError, reason):
                    controller.instances(model, sources)
        bad, sources = imported(TOP.replace(".fcClear(reset)", ".fcClear(~reset)", 1))
        with self.assertRaisesRegex(ValueError, "reset"):
            controller.instances(bad, sources)

    def test_reject_inconsistent_write_lanes(self):
        model, sources = imported()
        _, leaf, pins = controller.instances(model, sources)[FIELDS[0]]
        with self.assertRaisesRegex(ValueError, "missing memory connection"):
            controller._packet(leaf, {k: v for k, v in pins.items() if k != "W0_mask"}, leaf, None)
        with self.assertRaisesRegex(ValueError, "width"):
            controller._packet(leaf, dict(pins, W0_addr=(2, "wrong")), leaf, None)
        for old, new, reason in [("W0_mask[0]", "W0_mask[1]", "mask lane"),
                                 ("W0_data[7:4]", "W0_data[3:0]", "data slice"),
                                 ("W0_mask[1]", "~W0_mask[1]", "unsupported memory enable")]:
            with self.subTest(change=new):
                bad = {**sources, "Mask.sv": LEAF.replace(old, new).encode()}
                _, changed, _ = controller.instances(model, bad)[FIELDS[0]]
                with self.assertRaisesRegex(ValueError, reason):
                    controller._packet(changed, pins, leaf, None)


if __name__ == "__main__":
    unittest.main()
