"""Translate the linked Rocket ICache lookup, response mux and refill-valid updates."""


def rocket_fair_views(product, out):
    from comb_proof import extract

    rtl = (product / "RocketTile.sv").read_text()
    second = {
        "s2_valid": 1, "s2_hit": 1,
        **{f"s2_tag_hit_{i}": 1 for i in range(4)},
        **{f"s2_dout_{i}": 32 for i in range(4)},
        "s2_tl_error": 1,
    }
    inputs = {
        "reset": 1, "s1_valid": 1, "io_s1_kill": 1, "io_s1_paddr": 32, "vb_array": 256,
        "rockettile_icache_tag_array_ext.RW0_rdata": 84,
        **{f"rockettile_icache_data_arrays_{i}_ext.RW0_rdata": 128 for i in range(4)},
        **second,
    }
    next_state = {name + ".next": bits for name, bits in second.items()}
    response = {"io_resp_valid": 1, "io_resp_bits_data": 32, "io_resp_bits_ae": 1}
    refill = {
        "reset": 1, "io_invalidate": 1, "invalidated": 1, "vb_array": 256,
        "r_counter": 8, "auto_master_out_d_valid": 1, "auto_master_out_d_bits_opcode": 3,
        "auto_master_out_d_bits_size": 4, "refill_paddr": 32,
        "repl_way_v0_prng.io_out_0": 1, "repl_way_v0_prng.io_out_1": 1,
    }
    code = extract(
        rtl, "Rocket_ICache", inputs, next_state, "lookup", slice=True,
        views=[("reply", second, response),
               ("refill", refill, {"vb_array.next": 256, "r_counter.next": 8})],
    )
    out.write_text("import Std.Tactic.BVDecide\nnamespace RocketFairViews\n"
                   + code + "end RocketFairViews\n")
