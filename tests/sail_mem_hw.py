"""Clocked memory datapath cuts in both tiles of the generated mixed product."""

import json
from pathlib import Path

SAIL = Path(__file__).resolve().parents[1] / "cold/sail"


def boom_views():
    yield ("boomDecode", {"io_enq_uop_inst": 32, "io_enq_uop_is_sfb": 1, "io_interrupt": 1},
           {"io_deq_uop_" + k: w for k, w in (("mem_cmd", 5), ("mem_size", 2), ("mem_signed", 1),
                                                ("imm_sel", 3), ("imm_packed", 20), ("pimm", 5))},
           "DecodeUnit")
    yield ("boomImm", {"rrd_uop_bits_imm_sel": 3, "rrd_uop_bits_pimm": 5, "io_rrd_immrf_resp": 64},
           {"exe_imm_data.next": 64}, "MemExeUnit_1")
    yield ("boomAddr", {"exe_rs1_data": 64, "exe_imm_data": 64}, {"io_agen_bits_data": 64}, "MemExeUnit_1")
    for module in ("MemExeUnit", "MemExeUnit_1"):
        yield ("boomData", {"exe_rs1_data": 64, "exe_uop_bits_stq_idx": 6,
                            "exe_uop_valid": 1, "exe_uop_bits_fu_code_2": 1},
               {"io_dgen_bits_data": 64, "io_dgen_bits_uop_stq_idx": 6, "io_dgen_valid": 1}, module)
    yield ("boomS2", {"s2_req_0_addr": 40, "s2_req_0_uop_mem_cmd": 5,
                       "s2_req_0_uop_mem_size": 2, "s2_req_0_data": 64},
           {"s3_req_REG_addr.next": 40, "s3_req_REG_uop_mem_cmd.next": 5,
            "s3_req_REG_uop_mem_size.next": 2, "amoalu_io_rhs_REG.next": 64},
           "BoomNonBlockingDCache")
    yield ("boomS3", {"s3_req_REG_addr": 40, "s3_req_REG_uop_mem_cmd": 5,
                       "s3_req_REG_uop_mem_size": 2, "amoalu_io_rhs_REG": 64, "s3_data_word": 128},
           {"amoalu.io_mask": 8, "dataWriteArb.io_in_0_bits_addr": 12,
            "dataWriteArb.io_in_0_bits_wmask": 2, "dataWriteArb.io_in_0_bits_data": 128},
           "BoomNonBlockingDCache")

    yield ("boomRead", {"dut.s2_req_0_addr": 40, "dut.s2_req_0_uop_mem_cmd": 5,
                        "dut.s2_req_0_uop_mem_size": 2, "dut.s2_req_0_uop_mem_signed": 1,
                        "dut.size_dat_padded": 128, "dut.s2_type": 3, "dut.s2_sc_REG": 1,
                        "dut.s2_lrsc_addr_match_0": 1}, {"dut.io_lsu_resp_0_bits_data": 64},
           "PrivateDCacheProbe")


def rocket_views():
    views = json.loads((SAIL / "IntegerViews.json").read_text())
    dx = views["rocketDX"]
    more = {"dut.ex_ctrl_mem": 1, "dut.ex_ctrl_mem_cmd": 5, "dut.ex_reg_mem_size": 2, "dut.ex_ctrl_rxs2": 1}
    yield ("rocketDecode", dx["inputs"] | more | {"dut.csr.io_status_v": 1, "dut.ibuf.io_inst_0_bits_inst_rs2": 5},
           dx["outputs"] | {k + ".next": width for k, width in more.items()}, dx["top"])
    yield ("rocketAddr", views["rocketX"]["inputs"], {"io_dmem_req_bits_addr": 40}, "Rocket_Rocket")
    yield ("rocketReq", {"ex_ctrl_mem_cmd": 5, "ex_reg_mem_size": 2, "ex_reg_inst": 32},
           {"io_dmem_req_bits_cmd": 5, "io_dmem_req_bits_size": 2, "io_dmem_req_bits_signed": 1},
           "Rocket_Rocket")
    yield ("rocketCapture", {"ex_reg_rs_bypass_1": 1, "ex_reg_rs_lsb_1": 2,
                              "ex_reg_rs_msb_1": 62, "mem_reg_wdata": 64, "wb_reg_wdata": 64,
                              "io_dmem_resp_bits_data_word_bypass": 64, "ex_reg_mem_size": 2,
                              "ex_reg_valid": 1, "ex_reg_replay": 1, "ex_reg_xcpt_interrupt": 1,
                              "ex_ctrl_rxs2": 1, "ex_ctrl_mem": 1, "ex_ctrl_mem_cmd": 5,
                              "mem_reg_valid": 1, "mem_reg_flush_pipe": 1, "mem_reg_rs2": 64},
           {"mem_reg_rs2.next": 64}, "Rocket_Rocket")
    yield ("rocketData", {"mem_ctrl_fp": 1, "io_fpu_store_data": 64, "mem_reg_rs2": 64},
           {"io_dmem_s1_data_data": 64}, "Rocket_Rocket")
    yield ("rocketS1", {"dut.s1_req_addr": 40, "dut.s1_req_cmd": 5, "dut.s1_req_size": 2,
                         "dut.io_cpu_s1_data_data": 64, "dut.io_cpu_s1_data_mask": 8, "dut.s1_valid": 1,
                         "nack": 1, "dut.pstore1_cmd": 5, "dut.pstore1_addr": 40,
                         "dut.pstore1_mask": 8, "dut.pstore1_data": 64},
           {"dut.pstore1_cmd.next": 5, "dut.pstore1_addr.next": 40, "dut.pstore1_mask.next": 8, "dut.pstore1_data.next": 64},
           "RocketStoreProbe")
    yield ("rocketS2", {"pstore1_cmd": 5, "pstore1_mask": 8, "pstore1_data": 64,
                         "s2_data_r": 64, "s2_data_r_1": 64}, {"amoalus_0.io_out": 64}, "Rocket_DCache")
    yield ("rocketRead", {"s2_req_addr": 40, "s2_req_cmd": 5, "s2_req_size": 2, "s2_req_signed": 1,
                           "s2_data_r": 64, "s2_data_r_1": 64, "lrscCount": 7, "lrscAddr": 34},
           {"io_cpu_resp_bits_data": 64, "io_cpu_resp_bits_data_word_bypass": 64}, "Rocket_DCache")


def _reject_crossed_store(rtl):
    from comb_proof import extract

    # Cross the two physical data halves in just one memory execution
    # unit. The native replica comparison must fail before projection.
    assignment = "assign io_dgen_bits_data = exe_rs1_data;"
    if rtl.count(assignment) != 2:
        raise ValueError("unexpected BOOM store generator count")
    damaged = rtl.replace(assignment,
                          "assign io_dgen_bits_data = {exe_rs1_data[31:0], exe_rs1_data[63:32]};", 1)
    (name, args, outputs, top), *peers = (v for v in boom_views() if v[0] == "boomData")
    try:
        extract(damaged, top, args, outputs, name, slice=True, views=peers)
    except ValueError as exc:
        if "unequal hardware replicas for boomData" not in str(exc):
            raise
    else:
        raise ValueError("accepted crossed BOOM store data")


def _address_fault(rtl):
    from comb_proof import extract

    select = "ex_ctrl_sel_alu1 == 2'h1 ? div_io_req_bits_in1"
    if rtl.count(select) != 1:
        raise ValueError("unexpected Rocket base address selector count")
    (view,) = (v for v in rocket_views() if v[0] == "rocketAddr")
    _, args, outputs, top = view
    fault = rtl.replace(select, select[:-1] + "2")
    return extract(fault, top, args, outputs, "rocketAddrFault", slice=True)


def mem_views(product, out):
    from comb_proof import extract

    sources = ["import Std.Tactic.BVDecide", "noncomputable section", "namespace MemHWViews",
               "set_option maxRecDepth 30000", "set_option maxHeartbeats 4000000"]
    for tile, views, probes in (
        ("RocketTile.sv", rocket_views(), [SAIL / "RocketStage.sv", SAIL / "MemHWProbe.sv"]),
        ("BoomTile.sv", boom_views(), [SAIL.parents[1] / "formal/ReplayObserve.sv"]),
    ):
        rtl = "\n".join(path.read_text() for path in [product / tile, *probes])
        (label, args, outputs, top), *peers = views
        sources.append(extract(rtl, top, args, outputs, label, slice=True, views=peers))
        if tile == "RocketTile.sv":
            sources.append(_address_fault(rtl))
        else:
            _reject_crossed_store(rtl)
    out.write_text("\n".join(sources + ["end MemHWViews", ""]))
