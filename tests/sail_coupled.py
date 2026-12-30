"""Follow one RocketTile fetch-queue output across the MEM and ID fanout."""

import json
from pathlib import Path


def coupled_views(product, out):
    from comb_proof import extract

    rtl = (product / "RocketTile.sv").read_text()
    # Reuse the passive IBuf clock observer from the fetch translation.
    probe = Path(__file__).resolve().parents[1] / "cold/sail/AdvanceProbe.sv"
    packet = {"pc": 40, "data": 32, "btb_taken": 1, "btb_bridx": 1, "replay": 1}
    regs = {"_reg": 1, "buf_pc": 40, "buf_data": 32, "buf_replay": 1}
    inputs = {
        "frontend.fq.io_deq_valid": 1,
        **{"frontend.fq.io_deq_bits_" + k: v for k, v in packet.items()},
        **{"core.ibuf." + k: v for k, v in regs.items()},
    }
    outputs = {
        "core.io_imem_resp_valid": 1,
        "core.ibuf.io_inst_0_valid": 1,
        "core.ibuf.io_pc": 40,
        "core.ibuf.io_inst_0_bits_inst_bits": 32,
        "core.ibuf.io_inst_0_bits_replay": 1,
        "core.ibuf.io_inst_0_bits_inst_rs1": 5,
        "core.ibuf.io_inst_0_bits_inst_rs2": 5,
        "core.ibuf.io_inst_0_bits_inst_rd": 5,
        "core.ibuf.io_inst_0_bits_rvc": 1,
    }
    code = extract(rtl + "\n" + probe.read_text(), "RocketTile", inputs, outputs, "decoder", slice=True)
    pin = ".io_imem_resp_valid             (_frontend_io_cpu_resp_valid)"
    if rtl.count(pin) != 1:
        raise ValueError("missing unique RocketTile response-valid connection")
    broken = rtl.replace(pin, pin.replace("(_frontend", "(~_frontend"))
    code += extract(
        broken,
        "RocketTile",
        {"frontend.fq.io_deq_valid": 1},
        {"core.io_imem_resp_valid": 1},
        "broken",
        slice=True,
    )
    # Collect the control registers omitted by ReachViews, with the same
    # operation, stall, MEM redirect, WB redirect and EX replay cuts.
    names = (
        "ex_reg_replay", "ex_reg_xcpt_interrupt", "ex_reg_xcpt", "ex_reg_flush_pipe",
        "ex_reg_rvc", "ex_ctrl_branch", "ex_ctrl_jal", "ex_ctrl_div", "ex_reg_load_use",
        "mem_reg_xcpt_interrupt", "mem_reg_xcpt", "mem_reg_flush_pipe", "mem_reg_rvc",
        "mem_ctrl_branch", "mem_ctrl_jal", "mem_reg_sfence",
    )
    held = {"dut." + k: 1 for k in names}
    ctrl = {
        "killed": 1, "mredirect": 1, "flush": 1, "replayEX": 1,
        "dut.ex_reg_valid": 1, "dut.ex_ctrl_mem": 1, "dut.ex_ctrl_jalr": 1,
        "dut.mem_reg_valid": 1, "dut.mem_ctrl_mem": 1, "dut.mem_ctrl_wxd": 1,
        "dut.mem_reg_inst": 32, "dut.ibuf.io_inst_0_valid": 1,
        "dut.ibuf.io_inst_0_bits_inst_rs2": 5, "dut.ex_ctrl_mem_cmd": 5,
        "dut.csr.io_status_debug": 1, "dut.csr.io_decode_0_write_flush": 1,
    }
    dx = json.loads((probe.parent / "IntegerViews.json").read_text())["rocketDX"]["inputs"]
    ctrl.update((k, v) for k, v in dx.items() if k.startswith("dut.") and not k.startswith("dut.ex_"))
    ctrl["dut.ibuf.io_inst_0_bits_inst_rd"] = 5
    code += extract(
        rtl + "\n" + (probe.parent / "ReachProbe.sv").read_text(),
        "ReachProbe", held | ctrl, {k + ".next": v for k, v in held.items()}, "controls", slice=True,
    )
    out.write_text(
        "import Std.Tactic.BVDecide\nnamespace CoupledViews\nset_option maxRecDepth 8192\n"
        + code
        + "end CoupledViews\n"
    )
