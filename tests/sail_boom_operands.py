"""Typed observation boundaries for the mixed BOOM integer operand path."""


def paths():
    yield (
        "committedHW",
        {"reset": 1}
        | {f"io_com_remap_reqs_{j}_{k}": w for j in range(3)
           for k, w in (("valid", 1), ("ldst", 6), ("pdst", 7))}
        | {f"com_map_table_{j}": 7 for j in range(32)},
        {f"com_map_table_{j}.next": 7 for j in range(32)},
        "RenameMapTable",
    )
    yield (
        "speculativeHW",
        {"reset": 1, "io_brupdate_b2_mispredict": 1, "io_brupdate_b2_uop_br_tag": 4, "io_rollback": 1}
        | {f"io_remap_reqs_{j}_{k}": w for j in range(3)
           for k, w in (("valid", 1), ("ldst", 6), ("pdst", 7))}
        | {f"{prefix}map_table_{r}": 7 for prefix in ("", "com_") for r in range(32)}
        | {f"br_snapshots_{tag}_{r}": 7 for tag in range(16) for r in range(32)},
        {f"map_table_{r}.next": 7 for r in range(32)},
        "RenameMapTable",
    )
    for lane in range(3):
        yield (
            "renameHW",
            {f"io_map_reqs_{lane}_lrs{j}": 6 for j in (1, 2)}
            | {f"map_table_{j}": 7 for j in range(32)},
            {f"io_map_resps_{lane}_prs{j}": 7 for j in (1, 2)},
            "RenameMapTable",
        )
        alu = f"alu_exe_unit_{lane}."
        ports = (2 * lane, 2 * lane + 1)
        fields = {"prs1": 7, "prs2": 7, "lrs1_rtype": 2, "lrs2_rtype": 2}
        arb = {"arb_uop_valid": 1}
        arb.update({"arb_uop_bits_" + k: w for k, w in fields.items()})
        arb.update({f"arb_uop_bits_iw_p{j}_bypass_hint": 1 for j in (1, 2)})
        read = {alu + "rrd_uop_bits_" + k: w for k, w in fields.items()}
        yield (
            "requestHW",
            {alu + k: w for k, w in arb.items()},
            {f"iregfile.io_arb_read_reqs_{j}_{k}": w
             for j in ports for k, w in (("valid", 1), ("bits", 7))}
            | {k + ".next": w for k, w in read.items()},
            "BoomCore",
        )
        yield (
            "operandHW",
            read | {f"iregfile.io_rrd_read_resps_{j}": 64 for j in ports}
            | {"int_bypasses_0_valid_REG": 1, "int_bypasses_0_bits_REG_uop_pdst": 7,
               "int_bypasses_0_bits_REG_data": 64}
            | {f"alu_exe_unit_{j}.io_alu_resp_{k}": w for j in range(3)
               for k, w in (("valid", 1), ("bits_uop_dst_rtype", 2), ("bits_uop_pdst", 7), ("bits_data", 64))},
            {alu + f"exe_rs{j}_data.next": 64 for j in (1, 2)},
            "BoomCore",
        )
    # The first six requests serve the three ALU lanes. The lower
    # priority ports also stay symbolic in the bank arbitration proof.
    for j in range(6):
        reg = "rrd_data_sel" + (f"_{j}" if j else "")
        yield (
            "chooseBankHW",
            {f"io_arb_read_reqs_{j}_valid": 1, f"io_arb_read_reqs_{j}_bits": 7},
            {f"rfs_{bank}.io_arb_read_reqs_{j}_{k}": w for bank in range(2)
             for k, w in (("valid", 1), ("bits", 6))}
            | {reg + ".next": 2},
            "BankedRF_1",
        )
        yield (
            "mergeBankHW",
            {reg: 2} | {f"rfs_{bank}.io_rrd_read_resps_{j}": 64 for bank in range(2)},
            {f"io_rrd_read_resps_{j}": 64},
            "BankedRF_1",
        )
        yield (
            "muxHW",
            {f"rrd_data_sels_{j}": 6} | {f"rf.regfile_ext.R{5-k}_data": 64 for k in range(6)},
            {f"io_rrd_read_resps_{j}": 64},
            "PartiallyPortedRF_1",
        )
        yield (
            "rowHW",
            {f"rf.io_rrd_read_resps_{j}_REG": 6},
            {f"rf.regfile_ext.R{5-j}_addr": 6, f"rf.regfile_ext.R{5-j}_en": 1},
            "PartiallyPortedRF_1",
        )
    yield (
        "scheduleHW",
        {f"io_arb_read_reqs_{j}_{k}": w for j in range(10)
         for k, w in (("valid", 1), ("bits", 6))},
        {f"rrd_data_sels_{j}.next": 6 for j in range(6)}
        | {f"rf.io_rrd_read_resps_{j}_REG.next": 6 for j in range(6)},
        "PartiallyPortedRF_1",
    )
    for j in range(5):
        yield (
            "storeHW",
            {f"io_write_ports_{j}_{k}": w for k, w in
             (("valid", 1), ("bits_addr", 7), ("bits_data", 64))},
            {f"rfs_{bank}.rf.regfile_ext.W{4-j}_{k}": w for bank in range(2)
             for k, w in (("en", 1), ("addr", 6), ("data", 64))},
            "BankedRF_1",
        )


def boom_operand_views(product, out):
    from comb_proof import extract

    (name, inputs, outputs, top), *views = paths()
    rtl = (product / "BoomTile.sv").read_text()
    logic = extract(rtl, top, inputs, outputs, name, slice=True, views=views)
    # The native translator merges replicated hardware cones only if
    # every expression agrees. Cross two inputs to test that boundary.
    for label, original, fault in (
        ("renameHW", "io_map_resps_1_prs1 = _GEN_53[io_map_reqs_1_lrs1",
         "io_map_resps_1_prs1 = _GEN_53[io_map_reqs_1_lrs2"),
        ("operandHW", ".io_rrd_irf_resps_0             (_iregfile_io_rrd_read_resps_4)",
         ".io_rrd_irf_resps_0             (_iregfile_io_rrd_read_resps_5)"),
    ):
        if original not in rtl:
            raise ValueError(f"missing {label} fault site")
        (_, args, results, module), *rest = (v for v in views if v[0] == label)
        try:
            extract(rtl.replace(original, fault, 1), module, args, results, label,
                    slice=True, views=rest)
        except ValueError as error:
            if f"unequal hardware replicas for {label}" not in str(error):
                raise
        else:
            raise ValueError(f"accepted crossed {label} inputs")
    out.write_text("import Std.Tactic.BVDecide\nnoncomputable section\nnamespace BoomOperandViews\n"
                   "set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n" +
                   logic + "\nend BoomOperandViews\n")
