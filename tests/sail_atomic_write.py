"""Select cache write cones from the same mixed product as AtomStageViews."""


def atomic_write_views(product, out):
    from comb_proof import extract

    def translate(core, unit, taps, views):
        rtl = (product / (core + "Tile.sv")).read_text()
        rtl += "\nmodule WriteProbe(input clock"
        rtl += "".join(f",output [{w - 1}:0] tap{k}" for k, w in taps.items())
        rtl += f");\n  {unit} dc(.clock(clock));\n"
        rtl += "".join(f"  assign tap{k} = dc.{k};\n" for k in taps)
        rtl += "endmodule\n"

        def bind(fields):
            return {("tap" if k in taps else "dc.") + k: w for k, w in fields.items()}

        [(name, inputs, outputs), *extra] = [(k, bind(i), bind(o)) for k, i, o in views]
        return extract(rtl, "WriteProbe", inputs, outputs, name, slice=True, views=extra)

    def nxt(fields):
        return {k + ".next": w for k, w in fields.items()}

    code = "import Std.Tactic.BVDecide\nnamespace AtomicWriteViews\n"
    control = {
        "size_dat_padded": 128,
        "s2_hit_0": 1,
        "s2_nack_0": 1,
    }
    capture = {
        "s2_req_0_addr": 40,
        "s2_req_0_uop_mem_size": 2,
        "s2_req_0_uop_mem_cmd": 5,
        "s2_req_0_data": 64,
        "s2_valid_REG": 1,
        "s2_send_nack_REG": 1,
        "lrsc_count": 7,
        "lrsc_addr": 34,
        "s2_type": 3,
        "s2_sc_REG": 1,
    }
    s3 = {
        "s3_req_REG_addr": 40,
        "s3_req_REG_uop_mem_size": 2,
        "s3_req_REG_uop_mem_cmd": 5,
        "s3_data_word": 128,
        "amoalu_io_rhs_REG": 64,
        "s3_valid": 1,
    }
    code += translate("Boom", "BoomNonBlockingDCache", control, [
        ("boom", capture | control, nxt(s3)),
    ])

    s1 = {
        "s1_req_addr": 40,
        "s1_req_size": 2,
        "s1_req_cmd": 5,
        "io_cpu_s1_data_data": 64,
        "io_cpu_s1_data_mask": 8,
        "s1_valid": 1,
        "s1_nack": 1,
    }
    first = {"pstore1_addr": 40, "pstore1_mask": 8, "pstore1_cmd": 5, "pstore1_data": 64}
    second = {"pstore2_addr": 40, "pstore2_storegen_mask": 8}
    second.update({"pstore2_storegen_data_r" + (f"_{i}" if i else ""): 8 for i in range(8)})
    advance = {
        "pstore1_held": 1,
        "s2_valid_hit_pre_data_ecc_and_waw": 1,
        "s2_req_cmd": 5,
        "s2_req_addr": 40,
        "lrscCount": 7,
        "lrscAddr": 34,
        "pstore2_valid": 1,
        "pstore_drain": 1,
    }
    taps = {"s1_nack": 1, "s2_data_word": 64, "s2_valid_hit_pre_data_ecc_and_waw": 1,
            "pstore_drain": 1, "s1_tag": 20, "_io_errors_bus_valid_T": 1}
    s2 = {"s2_req_addr": 40, "s2_req_size": 2, "s2_req_cmd": 5, "s2_req_signed": 1}
    fetch = {
        "s1_req_addr": 40, "s1_req_size": 2, "s1_req_cmd": 5, "s1_req_signed": 1,
        "s1_valid": 1, "s1_nack": 1, "s1_tag": 20, "_io_errors_bus_valid_T": 1,
        "auto_out_d_bits_opcode": 3, "uncachedReqs_0_addr": 40, "uncachedReqs_0_size": 2,
        "uncachedReqs_0_signed": 1,
    }
    code += translate("Rocket", "Rocket_DCache", taps, [
        ("rocket", {"pstore1_mask": 8, "pstore1_cmd": 5, "s2_data_word": 64, "pstore1_data": 64},
         {"amoalus_0.io_out": 64}),
        ("capture", s1 | first, nxt(first)),
        ("request", fetch | s2, nxt(s2)),
        ("advance", advance | {"pstore1_addr": 40, "pstore1_mask": 8, "amoalus_0.io_out": 64} | second,
         nxt(second)),
    ])
    out.write_text(code + "end AtomicWriteViews\n")
