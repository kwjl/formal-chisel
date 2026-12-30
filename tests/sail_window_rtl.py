"""CIRCT views of the BOOM integer completion path and all three ROB banks."""


def views():
    for lane in range(3):
        bank = "rob.rob_bsy_" if lane == 0 else f"rob.rob_bsy_{lane}_"
        ports = {
            "rob.rob_state": 2, "rob.rob_tail": 5, f"rob.io_enq_valids_{lane}": 1,
            f"rob.io_enq_uops_{lane}_is_fence": 1, f"rob.io_enq_uops_{lane}_is_fencei": 1,
        }
        for i in range(7):
            ports |= {f"rob.io_wb_resps_{i}_valid": 1, f"rob.io_wb_resps_{i}_bits_uop_rob_idx": 7}
        for i in range(3):
            ports |= {f"rob.io_lsu_clr_bsy_{i}_valid": 1, f"rob.io_lsu_clr_bsy_{i}_bits": 7}
        regs = {bank + str(i): 1 for i in range(32)}
        yield f"bank{lane}", ports | regs, {key + ".next": 1 for key in regs}
    for lane in range(3):
        alu = f"alu_exe_unit_{lane}.io_alu_resp_"
        p = f"rob_io_wb_resps_{lane + 2}_"
        yield ("capture", {alu + "valid": 1, alu + "bits_uop_rob_idx": 7, alu + "bits_uop_pdst": 7,
                           alu + "bits_uop_br_mask": 16, alu + "bits_predicated": 1,
                           **{f"brinfos_{i}_{k}": w for i in range(3) for k, w in
                              (("valid", 1), ("bits_mispredict", 1), ("bits_uop_br_tag", 4))},
                           "rob.io_flush_valid": 1, p + "valid_REG": 1},
               {p + "valid_REG_1.next": 1, p + "bits_REG_uop_rob_idx.next": 7,
                p + "bits_REG_uop_pdst.next": 7, p + "bits_REG_predicated.next": 1,
                p + "valid_REG.next": 1})
        yield ("consumer", {p + "valid_REG_1": 1, p + "bits_REG_uop_rob_idx": 7,
                            p + "bits_REG_uop_pdst": 7, p + "bits_REG_predicated": 1},
               {f"rob.io_wb_resps_{lane + 2}_{k}": w for k, w in
                (("valid", 1), ("bits_uop_rob_idx", 7), ("bits_uop_pdst", 7), ("bits_predicated", 1))})


def _reject_crossed_index(rtl):
    from comb_proof import extract

    original = ".io_wb_resps_3_bits_uop_rob_idx (rob_io_wb_resps_3_bits_REG_uop_rob_idx)"
    if rtl.count(original) != 1:
        raise ValueError("unexpected integer completion connection count")
    # Both tags are seven bits. Swap one physical destination into the
    # ROB index port. The three translated consumers must now disagree.
    damaged = rtl.replace(original, original.replace("_REG_uop_rob_idx", "_REG_uop_pdst"))
    (name, inputs, outputs), *peers = (v for v in views() if v[0] == "consumer")
    try:
        extract(damaged, "BoomCore", inputs, outputs, name, slice=True, views=peers)
    except ValueError as error:
        if "unequal hardware replicas for consumer" not in str(error):
            raise
    else:
        raise ValueError("accepted crossed ALU index in ROB completion")


def window_views(product, out):
    from comb_proof import extract

    rtl = (product / "BoomTile.sv").read_text()
    (name, inputs, outputs), *peers = views()
    result = extract(rtl, "BoomCore", inputs, outputs, name, slice=True, views=peers)
    _reject_crossed_index(rtl)
    # Prevent generation of executable IR for the 32-result tuple.
    # Only the Lean kernel and bit-vector proofs consume these banks.
    for i in range(3):
        prefix = f"def bank{i} "
        if result.count(prefix) != 1:
            raise ValueError("missing ROB busy bank")
        result = result.replace(prefix, "noncomputable " + prefix)
    out.write_text("import Std.Tactic.BVDecide\nnoncomputable section\nnamespace WindowRTLViews\n"
                   "set_option maxRecDepth 30000\nset_option maxHeartbeats 8000000\n"
                   + result + "\nend WindowRTLViews\n")
