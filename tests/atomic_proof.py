#!/usr/bin/env python3
"""Check the emitted Lean theorems and reject changes in each atomic RTL cone."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "cold/chipyard"
sys.path.insert(0, str(SOURCES))

from atomic_proof import certificate
from comb_proof import extract


def check(out, proof, failures=()):
    path = out / "AtomicTest.lean"
    code = f"import Std\nnamespace NativeSystem\n{proof}\nend NativeSystem\n"
    path.write_text(code)
    lean = ROOT / ".tools/lean/bin/lean"
    proc = subprocess.run(
        [os.getenv("LEAN") or (str(lean) if lean.is_file() else "lean"), "-DwarningAsError=true", path],
        check=False,
        capture_output=True,
        text=True,
        timeout=60,
    )
    # A syntax error or a translation failure is not a counterexample.
    diagnostics = proc.stdout + proc.stderr
    found = []
    for line in re.findall(r"AtomicTest.lean:(\d+):\d+: error: .*counterexample", diagnostics):
        prefix = "\n".join(code.splitlines()[: int(line)])
        found.append(re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1])
    if (
        proc.returncode != int(bool(failures))
        or diagnostics.count("error:") != len(failures)
        or sorted(found) != sorted(failures)
    ):
        raise AssertionError(f"expected counterexamples for {failures}, got {found}\n{diagnostics}")


def expect_rejection(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError(f"{f.__name__} accepted an unsupported input")


def test(out):
    # Check caller-selected argument and tuple order against a different port order.
    fragment = extract(
        "module T(input [7:0] b, a, output [7:0] y, output p); assign y=a-b; assign p=a>b; endmodule",
        "T",
        {"a": 8, "b": 8},
        {"p": 1, "y": 8},
        "ports",
    )
    fragment += """
example (a b : BitVec 8) : ports a b = (BitVec.ofBool (b.ult a), a-b) := by
  unfold ports
  bv_decide
"""
    # One-bit Boolean intermediates feed both a wide mux and a packed
    # output. Compare them to the original bit-vector circuit for all inputs.
    fragment += extract(
        """module Logic(input [3:0] a, b, input en, c, output [3:0] y, output [1:0] flags);
           wire take = (en & a[2]) | ((a > b) ^ c);
           assign y = take ? a : b;
           assign flags = {take ? a[0] : b[0], take};
           endmodule""",
        "Logic",
        {"a": 4, "b": 4, "en": 1, "c": 1},
        {"y": 4, "flags": 2},
        "selectHW",
    )
    fragment += """
example (a b : BitVec 4) (en c : BitVec 1) :
    let take := (en &&& a.extractLsb' 2 1) ||| (BitVec.ofBool (b.ult a) ^^^ c)
    let y := if take = 1 then a else b
    selectHW a b en c = (y, y.extractLsb' 0 1 ++ take) := by
  simp only [selectHW, Prod.mk.injEq]
  bv_decide
"""
    expect_rejection(
        extract,
        "module T(input c, d, output reg q); always @(posedge c) q <= d; endmodule",
        "T",
        {"c": 1, "d": 1},
        {"q": 1},
        "stateful",
    )
    manager, bridge = out / "NativeFabric.sv", out / "NativeAXI4TL.sv"
    fabric, axi = (SOURCES / manager.name).read_text(), (SOURCES / bridge.name).read_text()
    manager.write_text(fabric)
    assert "theorem request_correct" not in certificate(out)
    bridge.write_text(axi)
    proof = certificate(out)
    assert proof == certificate(out)
    check(out, fragment + proof)

    # Independent edits to four disjoint outputs. Require Lean to exhibit
    # a concrete witness for each broken contract in the same run.
    expected = ("modified_correct", "request_correct", "only_valid", "reply_correct")
    manager.write_text(fabric.replace("z = x + y;", "z = x - y;"))
    bridge.write_text(
        axi.replace("locked ? (writing ? 6'd2 : 6'd1)", "locked ? (writing ? 6'd1 : 6'd2)")
        .replace("(special && w_mask != enabled)", "1'b0")
        .replace("&& exclusive_ok ?", "&& !exclusive_ok ?", 1)
    )
    check(out, certificate(out), expected)
    manager.write_text(fabric.replace("!atomic_op_q[1]", "!atomic_op_q[2]"))
    bridge.write_text(
        axi.replace("address[3] ? {mask", "!address[3] ? {mask")
        .replace("WT == 0 || len != 0", "len != 0")
        .replace("upper[tag] ?", "!upper[tag] ?")
    )
    check(out, certificate(out), expected)
    bridge.unlink()
    manager.write_text(fabric.replace("lane_select[t] = base_q[3:2]", "lane_select[t] = base_q[4:3]"))
    check(out, certificate(out), ("modified_correct",))
    manager.write_text(fabric.replace("payload_q[0] <= modified;", "payload_q[0] <= resp_data;"))
    expect_rejection(certificate, out)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        test(Path(directory))
