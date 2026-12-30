"""Bind all BOOM load queue entries, response arbitration and tile routes to CIRCT."""

from pathlib import Path


def views():
    for i in range(24):
        yield (
            f"row{i}",
            {
                "do_st_search_0": 1,
                "lcam_stq_idx_0": 6,
                "lcam_addr_0": 40,
                "_lcam_mask_mask_T_14": 8,
                "_GEN_1135": 1,
                "_GEN_1161": 1,
                "wb_ldst_forward_ldq_idx_0": 6,
                **{
                    f"dis_uops_{j}_{k}": v
                    for j in range(3)
                    for k, v in [
                        ("valid", 1),
                        ("bits_uses_ldq", 1),
                        ("bits_ldq_idx", 6),
                    ]
                },
                f"ldq_valid_{i}": 1,
                f"ldq_addr_{i}_valid": 1,
                f"ldq_addr_is_virtual_{i}": 1,
                f"ldq_addr_{i}_bits": 40,
                f"ldq_ld_byte_mask_{i}": 8,
                f"ldq_next_stq_idx_{i}": 6,
                f"ldq_uop_{i}_stq_idx": 6,
                f"ldq_executed_{i}": 1,
                f"ldq_succeeded_{i}": 1,
                f"ldq_forward_std_val_{i}": 1,
                f"ldq_forward_stq_idx_{i}": 6,
                f"ldq_order_fail_{i}": 1,
                f"ldq_observed_{i}": 1,
                "fired_release_0": 1,
                "io_dmem_resp_0_valid": 1,
                "io_dmem_resp_0_bits_uop_ldq_idx": 6,
                "io_dmem_resp_0_bits_uop_uses_ldq": 1,
                "io_dmem_ll_resp_valid": 1,
                "io_dmem_ll_resp_bits_uop_ldq_idx": 6,
                "io_dmem_ll_resp_bits_uop_uses_ldq": 1,
                "w1_valid": 1,
                "iresp_0_valid": 1,
                "fresp_0_valid": 1,
                "wb_ldst_forward_valid_0": 1,
                "io_dmem_resp_0_bits_uop_uses_stq": 1,
                "io_dmem_ll_resp_bits_uop_uses_stq": 1,
            },
            {f"ldq_{k}_{i}.next": 1 for k in ("order_fail", "observed", "succeeded")},
        )
    yield (
        "ordering",
        {f"ldq_{k}_{i}": 1 for k in ("order_fail", "valid") for i in range(24)},
        {"ld_xcpt_valid": 1},
    )
    yield (
        "search",
        {
            "fired_store_agen_REG": 1,
            "fired_store_retry_REG": 1,
            "mem_tlb_miss_0": 1,
            "mem_incoming_uop_0_stq_idx": 6,
            "lcam_stq_idx_reg": 6,
            "lcam_addr_REG": 32,
            "mem_stq_incoming_e_0_bits_uop_mem_size": 2,
            "mem_stq_retry_e_bits_uop_mem_size": 2,
            "fired_load_agen_REG": 1,
            "fired_load_agen_exec_REG": 1,
            "fired_load_retry_REG": 1,
            "fired_load_wakeup_REG": 1,
            "fired_release_0": 1,
            "lcam_addr_REG_1": 32,
            "mem_paddr_0": 40,
            "mem_ldq_incoming_e_0_bits_uop_mem_size": 2,
            "mem_ldq_retry_e_bits_uop_mem_size": 2,
            "mem_ldq_wakeup_e_bits_uop_mem_size": 2,
        },
        {
            "do_st_search_0": 1,
            "lcam_stq_idx_0": 6,
            "lcam_addr_0": 40,
            "_lcam_mask_mask_T_14": 8,
        },
    )
    yield (
        "reply",
        {
            "io_dmem_resp_0_valid": 1,
            "io_dmem_resp_0_bits_uop_uses_ldq": 1,
            "io_dmem_resp_0_bits_uop_uses_stq": 1,
            "io_dmem_resp_0_bits_data": 64,
            "io_dmem_ll_resp_valid": 1,
            "io_dmem_ll_resp_bits_uop_uses_ldq": 1,
            "io_dmem_ll_resp_bits_uop_uses_stq": 1,
            "io_dmem_ll_resp_bits_data": 64,
            "w1_valid": 1,
            "wb_ldst_forward_valid_0": 1,
            "wb_ldst_forward_e_REG_uop_dst_rtype": 2,
            "wb_ldst_forward_ld_addr_0": 40,
            "wb_ldst_forward_e_REG_uop_mem_size": 2,
            "wb_ldst_forward_e_REG_uop_mem_signed": 1,
            "fwdWord": 64,
            "respMask": 16,
            "io_core_brupdate_b1_mispredict_mask": 16,
            "io_core_exception": 1,
            "intFile": 1,
            "fpFile": 1,
        },
        {
            "iresp_0_valid": 1,
            "fresp_0_valid": 1,
            "io_core_iresp_0_REG_valid.next": 1,
            "io_core_iresp_0_REG_bits_data.next": 64,
            "io_dmem_ll_resp_ready": 1,
        },
    )


def bind(src):
    rename = {
        "do_st_search_0": "stores",
        "lcam_stq_idx_0": "storeTag",
        "lcam_addr_0": "address",
        "_lcam_mask_mask_T_14": "mask",
        "_GEN_1135": "loadHazard",
        "_GEN_1161": "storeHazard",
        "iresp_0_valid": "integerResponse",
        "fresp_0_valid": "floatResponse",
        "wb_ldst_forward_valid_0": "forwarded",
        "ld_xcpt_valid": "ordering",
        "intFile": "intFile",
        "fpFile": "fpFile",
        "respMask": "respMask",
        "fwdWord": "fwdWord",
    }
    return {rename.get(k, "dut." + k): v for k, v in src.items()}


def tile():
    d = {
        f"io_lsu_{port}_{field}": w
        for port in ["resp_0", "ll_resp"]
        for field, w in (
            ("valid", 1),
            ("bits_uop_uses_ldq", 1),
            ("bits_uop_uses_stq", 1),
            ("bits_uop_ldq_idx", 6),
            ("bits_data", 64),
        )
    }
    c = {
        f"io_core_iresp_0_{field}": w
        for field, w in (
            ("valid", 1),
            ("bits_uop_rob_idx", 7),
            ("bits_uop_pdst", 7),
            ("bits_data", 64),
            ("bits_uop_br_mask", 16),
        )
    }
    return (
        "tile",
        {"dcache." + k: v for k, v in d.items()}
        | {"lsu." + k: v for k, v in c.items()},
        {"lsu." + k.replace("io_lsu", "io_dmem"): v for k, v in d.items()}
        | {"core." + k.replace("io_core", "io_lsu"): v for k, v in c.items()},
        "BoomTile",
    )


def queue_views(product, out):
    from comb_proof import extract

    probe = Path(__file__).resolve().parents[1] / "cold/sail/QueueRTLProbe.sv"
    rtl = (product / "BoomTile.sv").read_text()
    (label, args, results), *peers = [(k, bind(a), bind(b)) for k, a, b in views()]
    # Cross the short response tag with the refill tag in a private copy.
    # Translate both tile connections in the same invocation. The mutation
    # must produce a concrete disagreement in the checked Lean witness.
    marker = "module BoomTile("
    if rtl.count(marker) != 1:
        raise ValueError("expected one BoomTile")
    top = rtl[rtl.index(marker) :].split("endmodule", 1)[0] + "endmodule"
    pin = ".io_dmem_resp_0_bits_uop_ldq_idx (_dcache_io_lsu_resp_0_bits_uop_ldq_idx)"
    if top.count(pin) != 1:
        raise ValueError("unexpected load queue tag wiring")
    crossed = top.replace(marker, "module QueueBadTile(").replace(
        pin, pin.replace("_dcache_io_lsu_resp_0", "_dcache_io_lsu_ll_resp")
    )
    good = tile()
    bad = ("crossed", good[1], good[2], "QueueBadTile")
    code = extract(
        f"{rtl}\n{probe.read_text()}\n{crossed}",
        "QueueRTLProbe",
        args,
        results,
        label,
        slice=True,
        views=peers + [good, bad],
    )
    out.write_text(
        "import Std.Tactic.BVDecide\nnamespace QueueRTLViews\n"
        + code
        + "\nend QueueRTLViews\n"
    )
