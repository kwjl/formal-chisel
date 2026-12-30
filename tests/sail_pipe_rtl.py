"""RocketTile pipeline cuts translated as a single hardware hierarchy."""

from pathlib import Path

SAIL = Path(__file__).resolve().parents[1] / "cold/sail"


def core(**pins):
    return {"core." + k: v for k, v in pins.items()}


def cache(**pins):
    return {"dcache." + k: v for k, v in pins.items()}


def arb(**pins):
    return {"dcacheArb." + k: v for k, v in pins.items()}


def nxt(pins):
    return {k + ".next": v for k, v in pins.items()}


def dut(**pins):
    return {"dut." + k: v for k, v in pins.items()}


def cuts():
    dreq = cache(io_cpu_req_valid=1, io_cpu_req_bits_tag=7, io_cpu_req_bits_cmd=5, io_cpu_req_bits_size=2)
    yield ("request", core(ex_reg_valid=1, ex_ctrl_mem=1, ex_reg_inst=32, ex_ctrl_fp=1, ex_ctrl_mem_cmd=5, ex_reg_mem_size=2)
           | arb(io_requestor_0_req_valid=1) | cache(io_cpu_req_ready=1),
           core(io_dmem_req_ready=1) | nxt(arb(s1_id=1)) | dreq, "RocketTile")
    stage1 = dut(s1_req_tag=7, s1_req_cmd=5, s1_req_size=2)
    yield ("stageOne", arb(s1_id=1, io_requestor_0_s1_kill=1) | core(io_dmem_s1_kill=1),
           nxt(arb(s2_id=1)) | cache(io_cpu_s1_kill=1), "RocketTile")
    yield ("capture", {"reset": 1, "canAccept": 1, "meta2": 1, "meta3": 1, "meta4": 1, "meta6": 1, "alt": 1, "data1": 1, "data2": 1}
           | dut(resetting=1, auto_out_d_valid=1)
           | dut(io_cpu_req_valid=1, io_cpu_req_bits_tag=7, io_cpu_req_bits_cmd=5, io_cpu_req_bits_size=2)
           | stage1 | dut(s1_valid=1), dut(io_cpu_req_ready=1) | nxt(dut(s1_valid=1) | stage1), "PipeRTLCache")
    stage2 = dut(s2_req_tag=7, s2_req_cmd=5, s2_req_size=2)
    yield ("advance", {"reset": 1, "nack": 1, "busGrant": 1, "cachedGrant": 1,
                       "uncachedGrant": 1, "grantData": 1}
           | dut(s1_valid=1, io_cpu_s1_kill=1) | stage1 | dut(uncachedReqs_0_tag=7, uncachedReqs_0_size=2)
           | stage2 | dut(s2_valid=1, s2_not_nacked_in_s1=1, doUncachedResp=1), nxt(dut(s2_valid=1, s2_not_nacked_in_s1=1, doUncachedResp=1) | stage2), "PipeRTLCache")
    yield ("finish", {"hit": 1, "uncached": 1}
           | dut(s2_valid=1, s2_not_nacked_in_s1=1, doUncachedResp=1, io_cpu_s2_xcpt_REG=1, auto_out_a_ready=1, s2_req_cmd=5,
                 s2_tlb_xcpt_pf_st=1, s2_tlb_xcpt_pf_ld=1, s2_tlb_xcpt_ma_st=1, s2_tlb_xcpt_ma_ld=1,
                 s2_tlb_xcpt_ae_st=1, s2_tlb_xcpt_ae_ld=1),
           dut(io_cpu_resp_valid=1, io_cpu_resp_bits_has_data=1, io_cpu_resp_bits_replay=1, io_cpu_s2_nack=1),
           "PipeRTLCache")
    yield ("returnBus", arb(s2_id=1) | cache(io_cpu_resp_valid=1, io_cpu_resp_bits_has_data=1, io_cpu_resp_bits_replay=1,
                                            io_cpu_s2_nack=1, s2_req_tag=7, io_cpu_resp_bits_data=64),
           core(io_dmem_resp_valid=1, io_dmem_resp_bits_has_data=1, io_dmem_resp_bits_replay=1,
                io_dmem_s2_nack=1, io_dmem_resp_bits_tag=7, io_dmem_resp_bits_data=64), "RocketTile")
    wb = dut(wb_reg_valid=1, wb_reg_inst=32, wb_ctrl_mem=1, wb_ctrl_wxd=1, wb_ctrl_csr=3,
             wb_ctrl_rocc=1, wb_ctrl_div=1, wb_ctrl_vec=1, wb_reg_wdata=64, wb_reg_replay=1)
    resp = dut(io_dmem_resp_valid=1, io_dmem_resp_bits_has_data=1, io_dmem_resp_bits_replay=1,
               io_dmem_s2_nack=1, io_dmem_resp_bits_tag=7, io_dmem_resp_bits_data=64)
    ll = {"dut.ll_arb.io_out_valid": 1, "dut.ll_arb.io_out_bits_tag": 5,
          "dut.ll_arb.io_out_bits_data": 64, "dut.csr.io_rw_rdata": 64}
    fault = dut(wb_reg_xcpt=1, io_dmem_s2_xcpt_pf_ld=1, io_dmem_s2_xcpt_pf_st=1,
                io_dmem_s2_xcpt_ae_ld=1, io_dmem_s2_xcpt_ae_st=1, io_dmem_s2_xcpt_ma_ld=1, io_dmem_s2_xcpt_ma_st=1)
    yield ("write", {"reset": 1, "dut._r": 32} | wb | resp | ll | fault,
           {"dut.csr.io_retire": 1, "dut.rf_ext.W0_en": 1, "dut.rf_ext.W0_addr": 5,
            "dut.rf_ext.W0_data": 64, "dut._r.next": 32}, "PipeRTLCore")
    yield ("retry", dut(ex_reg_valid=1, ex_reg_replay=1, ex_ctrl_mem=1, ex_ctrl_div=1, ex_reg_load_use=1,
                        wb_ctrl_mem=1, io_dmem_resp_valid=1, io_dmem_req_ready=1) | {"dut.div.io_req_ready": 1},
           {"retry": 1}, "PipeRTLCore")
    decode = {"use1": 1, "use2": 1, "define": 1, "amo": 1, "fence": 1, "fp": 1, "memory": 1, "divide": 1, "csr": 3,
              "dut.ibuf.io_inst_0_bits_inst_rs1": 5, "dut.ibuf.io_inst_0_bits_inst_rs2": 5,
              "dut.ibuf.io_inst_0_bits_inst_rd": 5, "dut.ibuf.io_inst_0_bits_inst_rs3": 5,
              "dut.ibuf.io_inst_0_bits_inst_bits": 32, "dut.ibuf.io_inst_0_valid": 1, "dut.ibuf.io_inst_0_bits_replay": 1,
              "takeMem": 1, "takeWb": 1, "dut.csr.io_interrupt": 1}
    pending = dut(ex_reg_valid=1, ex_reg_inst=32, ex_ctrl_wxd=1, ex_ctrl_mem=1, ex_ctrl_div=1, ex_ctrl_fp=1,
                  ex_ctrl_csr=3, ex_ctrl_jalr=1, ex_ctrl_wfd=1, mem_reg_valid=1, mem_reg_inst=32,
                  mem_ctrl_wxd=1, mem_ctrl_mem=1, mem_reg_slow_bypass=1, mem_ctrl_csr=3, mem_ctrl_mul=1,
                  mem_ctrl_div=1, mem_ctrl_fp=1, mem_ctrl_rocc=1, mem_ctrl_vec=1, mem_ctrl_wfd=1,
                  wb_reg_valid=1, wb_reg_inst=32, wb_ctrl_mem=1, wb_ctrl_wxd=1, wb_ctrl_rocc=1, wb_ctrl_div=1,
                  wb_ctrl_vec=1, wb_ctrl_wfd=1, _r=32, _r_1=32, ex_reg_load_use=1)
    misc = {"dut.csr.io_singleStep": 1, "dut.csr.io_decode_0_fp_csr": 1, "dut.csr.io_csr_stall": 1,
            "dut.div.io_req_ready": 1, "dut.div.io_resp_valid": 1, "dut.ll_arb.io_out_valid": 1,
            "dut.ll_arb.io_out_bits_tag": 5} | dut(io_fpu_fcsr_rdy=1, io_fpu_dec_ren1=1, io_fpu_dec_ren2=1,
              io_fpu_dec_ren3=1, io_fpu_dec_wen=1, blocked=1, io_dmem_perf_grant=1, io_dmem_ordered=1,
              id_reg_fence=1, id_reg_pause=1, io_dmem_resp_valid=1, io_dmem_resp_bits_has_data=1,
              io_dmem_resp_bits_replay=1, io_dmem_resp_bits_tag=7)
    yield ("decode", decode | pending | misc,
           {"hazard": 1, "dut.ex_reg_valid.next": 1, "dut.ex_reg_load_use.next": 1}, "PipeRTLCore")


def pipe_views(product, out):
    from comb_proof import extract

    tile = (product / "RocketTile.sv").read_text()
    rtl = tile + "\n" + (SAIL / "PipeRTLProbe.sv").read_text()
    (name, pins, outputs, top), *views = cuts()
    normal = extract(rtl, top, pins, outputs, name, slice=True, views=views)
    # Route cache hits by the FP bit instead of the requester bit.
    select = "assign io_requestor_1_resp_valid = io_mem_resp_valid & io_mem_resp_bits_tag[0];"
    if tile.count(select) != 1:
        raise ValueError("unexpected Rocket response selector count")
    mutant = tile.replace(select, select.replace("tag[0]", "tag[1]"))
    (_, pins, outputs, top), = [v for v in views if v[0] == "returnBus"]
    wrong = extract(mutant, top, pins, outputs, "ownerFault", slice=True)
    out.write_text("import Std.Tactic.BVDecide\nnamespace PipeRTLViews\nset_option maxRecDepth 10000\n"
                   + normal + wrong + "end PipeRTLViews\n")
