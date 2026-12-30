"""Expose Rocket's omitted replay register in the existing pipeline projection."""

from pathlib import Path

SAIL = Path(__file__).resolve().parents[1] / "cold/sail"


def recovery_views(product, out):
    from comb_proof import extract

    rtl = (product / "RocketTile.sv").read_text()
    harness = (SAIL / "ReachProbe.sv").read_text()
    code = extract(
        rtl + "\n" + harness, "ReachProbe", {"flush": 1, "mredirect": 1, "replayEX": 1, "dut.mem_reg_replay": 1},
        {"dut.mem_reg_replay.next": 1}, "memReplay", slice=True,
    )
    control = (SAIL / "RecoveryProbe.sv").read_text()
    code += extract(
        rtl + "\n" + control, "RecoveryProbe",
        {
            "dut.mem_reg_valid": 1, "dut.mem_reg_pc": 40, "dut.mem_reg_inst": 32,
            "dut.mem_ctrl_jalr": 1, "dut.mem_reg_wdata": 64, "dut.mem_reg_sfence": 1,
            "dut.mem_ctrl_jal": 1, "dut.mem_ctrl_branch": 1, "dut.mem_br_taken": 1,
            "dut.mem_reg_rvc": 1, "dut.mem_reg_xcpt": 1, "dut.ex_reg_valid": 1,
            "dut.ex_reg_pc": 40, "dut.ex_reg_replay": 1, "dut.ex_reg_xcpt_interrupt": 1,
            "dut.ibuf.io_inst_0_valid": 1, "dut.ibuf.io_pc": 40, "response": 1,
        },
        {"halfPC": 39, "redirect": 1}, "resolve", slice=True,
    )
    out.write_text("import Std.Tactic.BVDecide\nnamespace RecoveryViews\n" + code + "end RecoveryViews\n")
