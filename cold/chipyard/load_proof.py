"""Project both BOOM v4 load response paths from a linked BoomTile.sv."""

import re

from fabric_proof import FORMAL, cone, equation
from permission_proof import check, logic, module, pins, reg

FIELDS = {
    "addr": 40,
    "uop_mem_size": 2,
    "uop_mem_signed": 1,
    "uop_mem_cmd": 5,
    "uop_ldq_idx": 6,
}


def arbiter(sv, dc, kind, instance, inputs, outputs):
    """Flatten the actual arbiter instance, keeping each port's width."""
    ports = pins(dc, kind, instance)
    prefix = "_" + instance + "_"
    check(ports, {name: prefix + name for name in outputs})
    body = [
        f"wire [{w - 1}:0] {prefix}{name} = {ports[name]};"
        for name, w in inputs.items()
    ]
    body += [f"wire [{w - 1}:0] {prefix}{name};" for name, w in outputs.items()]
    body.append(
        re.sub(
            r"\b(\w+)\b",
            lambda m: prefix + m[1] if m[1] in ports else m[1],
            module(sv, kind),
        )
    )
    return "\n".join(body)


def launch(sv, dc):
    meta = arbiter(
        sv,
        dc,
        "Arbiter6_BoomL1MetaReadReq",
        "metaReadArb",
        {
            "io_out_ready": 1,
            **{
                f"io_in_{j}_{k}": w
                for j in range(5)
                for k, w in (("valid", 1), ("bits_req_0_idx", 6))
            },
        },
        {
            **{f"io_in_{j}_ready": 1 for j in range(5)},
            "io_out_valid": 1,
            "io_out_bits_req_0_idx": 6,
        },
    )
    data = arbiter(
        sv,
        dc,
        "Arbiter3_BoomL1DataReadReq",
        "dataReadArb",
        {
            "io_in_2_bits_valid_0": 1,
            **{
                f"io_in_{j}_{k}": w
                for j in range(3)
                for k, w in (("valid", 1), ("bits_req_0_addr", 12))
            },
        },
        {
            "io_in_1_ready": 1,
            "io_in_2_ready": 1,
            "io_out_valid": 1,
            "io_out_bits_req_0_addr": 12,
            "io_out_bits_valid_0": 1,
        },
    )
    file = pins(dc, "BoomMSHRFile", "mshrs")
    check(
        file,
        {
            "io_replay_ready": "_metaReadArb_io_in_0_ready",
            **{
                "io_replay_" + k: "_mshrs_io_replay_" + k
                for k in ("valid", "bits_way_en", *("bits_" + k for k in FIELDS))
            },
        },
    )
    for name in (*("req_0_" + k for k in FIELDS), "type", "send_resp_REG"):
        old = "s1_" + name if name != "send_resp_REG" else "s1_send_resp_or_nack_0"
        if reg(dc, "s2_" + name) != old:
            raise ValueError("unexpected load pipeline connection " + name)
    if reg(dc, "s1_replay_way_en") != "_mshrs_io_replay_bits_way_en":
        raise ValueError("disconnected replay way")
    array = pins(dc, "BoomDuplicatedDataArray", "data")
    fields = {
        "io_lsu_req_valid": 1,
        "io_lsu_req_bits_0_valid": 1,
        **{"io_lsu_req_bits_0_bits_" + k: w for k, w in FIELDS.items()},
        "_mshrs_io_replay_valid": 1,
        **{"_mshrs_io_replay_bits_" + k: w for k, w in FIELDS.items()},
        "_meta_0_io_read_ready": 1,
        "_mshrs_io_resp_valid": 1,
        "_wb_io_data_req_valid": 1,
        "_wb_io_data_req_bits_addr": 12,
        "_wb_io_meta_read_valid": 1,
        "_wb_io_meta_read_bits_idx": 6,
        "_wb_io_meta_read_bits_tag": 20,
        "_prober_io_meta_read_valid": 1,
        "_prober_io_meta_read_bits_idx": 6,
        "_prober_io_meta_read_bits_tag": 20,
        "_mshrs_io_meta_read_valid": 1,
        "_mshrs_io_meta_read_bits_idx": 6,
        "_mshrs_io_meta_read_bits_tag": 20,
    }
    body = f"""
assign lsuReady = {equation(dc, "io_lsu_req_ready")};
assign replayReady = {file["io_replay_ready"]};
assign sendD = {reg(dc, "s1_send_resp_or_nack_0")};
assign kindD = {reg(dc, "s1_type")};
assign ren = {array["io_read_0_valid"]};
wire [11:0] ra = {array["io_read_0_bits_addr"]};
assign readRow = ra[11:4];
assign metaEn = _metaReadArb_io_out_valid;
assign metaIdx = _metaReadArb_io_out_bits_req_0_idx;
"""
    for k in FIELDS:
        body += f"assign out_{k} = {reg(dc, 's1_req_0_' + k)};\n"
    return cone(
        "launchHW",
        fields,
        {
            "lsuReady": 1,
            "replayReady": 1,
            "sendD": 1,
            "kindD": 3,
            "ren": 1,
            "readRow": 8,
            "metaEn": 1,
            "metaIdx": 6,
            **{"out_" + k: w for k, w in FIELDS.items()},
        },
        meta + "\n" + data + "\n" + logic(dc, fields, body),
    )


def port(dc):
    fields = {
        **{"s2_req_0_" + k: w for k, w in FIELDS.items()},
        "size_dat_padded": 128,
        "s2_type": 3,
        "s2_valid_REG": 1,
        "s2_send_resp_REG": 1,
        "s2_hit_0": 1,
        "s2_nack_hit_0": 1,
        "s2_nack_victim_0": 1,
        "s2_sc_REG": 1,
        "s2_lrsc_addr_match_0": 1,
    }
    body = f"""
assign validD = {equation(dc, "io_lsu_resp_0_valid")};
assign indexD = {equation(dc, "io_lsu_resp_0_bits_uop_ldq_idx")};
assign dataD = {equation(dc, "io_lsu_resp_0_bits_data")};"""
    return cone(
        "portHW",
        fields,
        {"validD": 1, "indexD": 6, "dataD": 64},
        logic(dc, fields, body),
    )


def certificate(out):
    sv = (out / "BoomTile.sv").read_text()
    dc = module(sv, "BoomNonBlockingDCache")
    return (
        (FORMAL / "Load.lean.in")
        .read_text()
        .replace("@logic@", launch(sv, dc) + port(dc))
    )


# Long-latency path. Each MSHR can respond from its own line buffer
# without allocating a way. Include the fifth, uncached arbiter input.
REPLY = {"valid": 1, "bits_uop_ldq_idx": 6, "bits_data": 64}


def drain(sv):
    ms = module(sv, "BoomMSHR")
    check(
        pins(ms, "BranchKillableQueue_1", "rpq"),
        {
            "io_deq_" + k: "_rpq_io_deq_" + k
            for k in ("valid", "bits_data", *("bits_" + k for k in FIELDS))
        },
    )
    fields = {
        "state": 5,
        "refill_ctr": 2,
        "_rpq_io_deq_valid": 1,
        **{"_rpq_io_deq_bits_" + k: w for k, w in FIELDS.items()},
        "_rpq_io_deq_bits_data": 64,
    }
    # Read offset is computed separately so the memory can be shared
    # directly with the Refill projection.
    offset = {k: fields[k] for k in ("state", "refill_ctr", "_rpq_io_deq_bits_addr")}
    a = cone(
        "offsetHW",
        offset,
        {"idx": 2},
        logic(ms, offset, "assign idx = " + equation(ms, "io_lb_read_offset") + ";"),
    )
    del fields["refill_ctr"]
    fields["io_lb_resp"] = 128
    body = "".join(
        "assign x_" + k + " = " + equation(ms, "io_resp_" + k) + ";\n" for k in REPLY
    )
    return a + cone(
        "drainHW",
        fields,
        {"x_" + k: w for k, w in REPLY.items()},
        logic(ms, fields, body),
    )


def arbitration(sv, file):
    kind = "Arbiter5_BoomDCacheResp"
    p = pins(file, kind, "resp_arb")
    arb = module(sv, kind)
    for j in range(5):
        src = f"mshrs_{j}" if j < 4 else "mmios_0"
        signals = {k: f"_{src}_io_resp_{k}" for k in REPLY}
        signals["ready"] = f"_resp_arb_io_in_{j}_ready"
        check(
            pins(file, "BoomMSHR" if j < 4 else "BoomIOMSHR", src),
            {"io_resp_" + k: v for k, v in signals.items()},
        )
        check(p, {f"io_in_{j}_" + k: v for k, v in signals.items()})
    check(
        p,
        {
            "io_out_ready": "_respq_io_enq_ready",
            **{"io_out_" + k: "_resp_arb_io_out_" + k for k in REPLY},
        },
    )
    fields = {f"io_in_{j}_" + k: w for j in range(5) for k, w in REPLY.items()}
    fields["io_out_ready"] = 1
    outputs = {
        **{"io_out_" + k: w for k, w in REPLY.items()},
        **{f"io_in_{j}_ready": 1 for j in range(5)},
    }
    body = "".join("assign " + k + " = " + equation(arb, k) + ";\n" for k in outputs)
    return cone("chooseHW", fields, outputs, logic(arb, fields | outputs, body))


def queue(sv, file):
    from replay_proof import writers

    dc = module(sv, "BoomNonBlockingDCache")
    check(
        pins(dc, "BoomMSHRFile", "mshrs"),
        {
            "io_resp_ready": "io_lsu_ll_resp_ready",
            "io_resp_valid": "_mshrs_io_resp_valid",
            "io_resp_bits_data": "io_lsu_ll_resp_bits_data",
            "io_resp_bits_uop_ldq_idx": "io_lsu_ll_resp_bits_uop_ldq_idx",
        },
    )
    if equation(dc, "io_lsu_ll_resp_valid") != "_mshrs_io_resp_valid":
        raise ValueError("invalid long latency response valid")
    check(
        pins(file, "BranchKillableQueue_8", "respq"),
        {
            "clock": "clock",
            "reset": "reset",
            "io_enq_ready": "_respq_io_enq_ready",
            **{"io_enq_" + k: "_resp_arb_io_out_" + k for k in REPLY},
            **{"io_deq_" + k: "io_resp_" + k for k in (*REPLY, "ready")},
        },
    )
    q = module(sv, "BranchKillableQueue_8")
    ram = pins(q, "ram_4x65", "ram_ext")
    check(
        ram,
        {
            "R0_addr": "deq_ptr_value",
            "R0_en": "1'h1",
            "R0_clk": "clock",
            "R0_data": "_ram_ext_R0_data",
            "W0_clk": "clock",
        },
    )
    shape = re.sub(r"\s+", "", module(sv, "ram_4x65"))
    if shape != (
        "varlogic[64:0]Memory[0:3];always@(posedgeW0_clk)beginif(W0_en)"
        "Memory[W0_addr]<=W0_data;endassignR0_data=R0_en?Memory[R0_addr]:65'bx;"
    ):
        raise ValueError("unsupported response RAM")
    # Flatten the dynamic lookup into fixed-width selects. CIRCT HW/comb
    # handles scalar shifts, but not the SV packed array in this extractor.
    packed = re.search(r"wire\s+\[3:0\]\[5:0\] _GEN_9\s*=\s*([^;]+);", q)
    expr = equation(q, "io_deq_bits_uop_ldq_idx")
    if not packed or expr != "_GEN_9[deq_ptr_value]":
        raise ValueError("unexpected load response ID lookup")
    regs = {
        **{f"valids_{j}": 1 for j in range(4)},
        **{f"uops_{j}_ldq_idx": 6 for j in range(4)},
    }
    fields = {
        "reset": 1,
        "enq_ptr_value": 2,
        "deq_ptr_value": 2,
        "maybe_full": 1,
        "io_deq_ready": 1,
        "io_brupdate_b1_mispredict_mask": 16,
        "io_flush": 1,
        "io_enq_bits_uop_br_mask": 16,
        "io_enq_bits_uop_uses_ldq": 1,
        "io_enq_bits_is_hella": 1,
        **{f"uops_{j}_br_mask": 16 for j in range(4)},
        **{f"uops_{j}_uses_ldq": 1 for j in range(4)},
        **{"io_enq_" + k: w for k, w in REPLY.items()},
        **regs,
        "k": 2,
        "old": 65,
    }
    valid = ",".join(f"n_valids_{j}" for j in reversed(range(4)))
    index = ",".join(f"n_uops_{j}_ldq_idx" for j in reversed(range(4)))
    body = "\n".join(f"logic [{w - 1}:0] n_{k};" for k, w in regs.items())
    body += (
        "\n"
        + writers(q, regs)
        + f"""
wire [3:0] v = {{{valid}}};
wire [23:0] id = {{{index}}};
wire [23:0] prev = {packed[1]};
assign alive = v[k];
assign ldq = id[k*6+:6];
assign payload = ({ram["W0_en"]}) && ({ram["W0_addr"]} == k) ? {ram["W0_data"]} : old;
assign ready = {equation(q, "io_enq_ready")};
assign push = do_enq;
assign pop = {equation(q, "io_deq_valid")};
assign tag = prev[deq_ptr_value*6+:6];
assign data = {equation(q, "io_deq_bits_data").replace("_ram_ext_R0_data", "old")};"""
    )
    return cone(
        "queueHW",
        fields,
        {
            "alive": 1,
            "ldq": 6,
            "payload": 65,
            "ready": 1,
            "push": 1,
            "pop": 1,
            "tag": 6,
            "data": 64,
        },
        logic(q, fields, body),
    )


def miss(out):
    sv = (out / "BoomTile.sv").read_text()
    file = module(sv, "BoomMSHRFile")
    return (
        (FORMAL / "LoadMiss.lean.in")
        .read_text()
        .replace(
            "@logic@",
            drain(sv) + arbitration(sv, file) + queue(sv, file) + io_device(sv, file),
        )
    )


def io_device(sv, file):
    """Project source 5 selection and the nonblocking MMIO response controller."""
    from replay_proof import writers

    dc = module(sv, "BoomNonBlockingDCache")
    dc_pins = pins(dc, "BoomMSHRFile", "mshrs")
    m = pins(file, "BoomIOMSHR", "mmios_0")
    check(
        dc_pins,
        {
            "io_mem_grant_ready": "_mshrs_io_mem_grant_ready",
            "io_mem_grant_bits_source": "auto_out_d_bits_source",
            "io_mem_grant_bits_data": "auto_out_d_bits_data",
        },
    )
    check(
        m,
        {
            "clock": "clock",
            "reset": "reset",
            "io_mem_ack_bits_data": "io_mem_grant_bits_data",
        },
    )
    d = {
        "auto_out_d_valid": 1,
        "auto_out_d_bits_source": 3,
        **{f"_mshrs_{j}_io_mem_grant_ready": 1 for j in range(4)},
    }
    valid = logic(
        dc, d, "wire io_mem_grant_valid = " + dc_pins["io_mem_grant_valid"] + ";"
    )
    path = logic(
        file,
        {**d, "io_mem_grant_valid": 1},
        "assign ack = "
        + m["io_mem_ack_valid"]
        + ";\nwire _mshrs_io_mem_grant_ready = "
        + equation(file, "io_mem_grant_ready")
        + ";",
    )
    ready = logic(
        dc,
        {**d, "_mshrs_io_mem_grant_ready": 1, "_wb_io_mem_grant_T_1": 1},
        "assign ready = " + equation(dc, "auto_out_d_ready") + ";",
    )
    route = cone(
        "ackHW",
        d,
        {"ack": 1, "ready": 1},
        valid
        + "\nwire [2:0] io_mem_grant_bits_source = auto_out_d_bits_source;\n"
        + path
        + "\n"
        + ready,
    )
    io = module(sv, "BoomIOMSHR")
    regs = {"state": 2, **{"req_" + k: w for k, w in FIELDS.items()}, "grant_word": 64}
    fields = {
        **regs,
        "reset": 1,
        "io_req_valid": 1,
        **{"io_req_bits_" + k: w for k, w in FIELDS.items()},
        "io_resp_ready": 1,
        "io_mem_access_ready": 1,
        "io_mem_ack_valid": 1,
        "io_mem_ack_bits_data": 128,
    }
    out = {
        "io_req_ready": 1,
        "io_mem_access_valid": 1,
        "io_mem_access_bits_opcode": 3,
        "io_mem_access_bits_size": 4,
        "io_mem_access_bits_source": 3,
        "io_mem_access_bits_address": 32,
        **{"io_resp_" + k: w for k, w in REPLY.items()},
    }
    body = (
        writers(io, regs)
        + "\n"
        + "\n".join("assign x_" + k + " = " + equation(io, k) + ";" for k in out)
    )
    outputs = {
        **{"n_" + k: w for k, w in regs.items()},
        **{"x_" + k: w for k, w in out.items()},
    }
    return route + cone("deviceHW", fields, outputs, logic(io, fields, body))


def tile_links(sv):
    """Trace both DCache ports to the LSU and both execution results to BoomCore."""
    tile = module(sv, "BoomTile")
    dc = pins(tile, "BoomNonBlockingDCache", "dcache")
    lsu = pins(tile, "LSU", "lsu")
    core = pins(tile, "BoomCore", "core")
    ports = {"req_ready": "_dcache_io_lsu_", "ll_resp_ready": "_lsu_io_dmem_"}
    for k in (
        "req_valid",
        "req_bits_0_valid",
        *("req_bits_0_bits_" + k for k in FIELDS),
    ):
        ports[k] = "_lsu_io_dmem_"
    for r in ("ll_resp_", "resp_0_"):
        for k in (*REPLY, "bits_uop_uses_stq", "bits_uop_uses_ldq"):
            ports[r + k] = "_dcache_io_lsu_"
    for unit, prefix in ((dc, "io_lsu_"), (lsu, "io_dmem_")):
        check(unit, {prefix + k: stem + k for k, stem in ports.items()})
    for unit, prefix in ((lsu, "io_core_"), (core, "io_lsu_")):
        check(
            unit,
            {
                prefix + side + "resp_0_" + k: "_lsu_io_core_" + side + "resp_0_" + k
                for k in ("valid", "bits_data")
                for side in "if"
            },
        )


def age(sv, unit):
    from fabric_proof import one

    def pack(expr):
        return "{" + ",".join(expr(j) for j in reversed(range(24))) + "}"

    # Both match vectors use the same slot order. Project the second
    # vector onto valid full coverage of the requested bytes.
    tail = unit[unit.index("ForwardingAgeLogic logic_0 (") :]
    first = pins(tail, "ForwardingAgeLogic", "logic_0")
    second = pins(tail, "ForwardingAgeLogic", "logic_1")
    for p, stem in ((first, "_logic_io_"), (second, "_logic_1_io_")):
        check(
            p,
            {
                "clock": "clock",
                "io_youngest": "logic_io_youngest",
                "io_found": stem + "found",
                "io_found_idx": stem + "found_idx",
            },
        )
    check(first, {"io_matches": "logic_io_matches"})
    expr = one(r"\blogic_io_matches\s*=\s*([^;]+);", unit)
    addr = pack(lambda j: f"addr_matches_0_{j}")
    suffix = "&" + pack(lambda j: f"age_matches_0_{j}") + "&fast_stq_valids"
    covered = pack(
        lambda j: (
            f"addr_matches_0_{j}&stq_data_{j}_valid&mask_union"
            + (f"_{j}" if j else "")
            + "==_lcam_mask_mask_T_14"
        )
    )
    if (
        re.sub(r"\s+", "", expr) != addr + suffix
        or re.sub(r"\s+", "", second["io_matches"]) != covered + suffix
    ):
        raise ValueError("unexpected store forwarding match ordering")
    age = module(sv, "ForwardingAgeLogic")
    if (
        equation(age, "io_found") != "found_match"
        or equation(age, "io_found_idx") != "found_idx"
    ):
        raise ValueError("unexpected forwarding priority output")
    fields = {"io_matches": 24, "io_youngest": 5}
    body = f"""assign win = {reg(age, "found_match")};
assign idx = {reg(age, "found_idx")};"""
    selector = cone(
        "priorityHW", fields, {"win": 1, "idx": 5}, logic(age, fields, body)
    )
    fields = {
        "_logic_io_found": 1,
        "_logic_io_found_idx": 5,
        "_logic_1_io_found": 1,
        "_logic_1_io_found_idx": 5,
        "wb_ldst_forward_valid_0_REG": 1,
        "wb_ldst_forward_valid_0_REG_1": 1,
    }
    body = "assign en = " + equation(unit, "wb_ldst_forward_valid_0") + ";"
    return selector + cone("enableHW", fields, {"en": 1}, body)


def execution(unit):
    from fabric_proof import one

    # All 24 STQ lanes are connected through parallel data and size
    # arrays. Check the padding, packed order and common index.
    for name, width, pattern in [
        ("_GEN_674", 63, "stq_data_{}_bits"),
        ("_GEN_624", 1, "stq_uop_{}_mem_size"),
    ]:
        packed = one(
            r"\[31:0\]\[" + str(width) + r":0\]\s+" + name + r"\s*=\s*([^;]+);", unit
        )
        values = [pattern.format(j if j < 24 else 0) for j in reversed(range(32))]
        if (
            re.sub(r"\s+", "", packed)
            != "{" + ",".join("{" + v + "}" for v in values) + "}"
        ):
            raise ValueError("invalid forwarding array " + name)
    section = unit[
        unit.index("        resp_uop_ldq_idx =") : unit.index(" _GEN_1289 =")
    ]
    if (
        "_GEN_1285 = _GEN_674[_logic_1_io_found_idx];" not in section
        or "_GEN_1287 = _GEN_1286[_GEN_624[_logic_1_io_found_idx]];" not in section
    ):
        raise ValueError("unexpected store forwarding data selector")
    section = "wire [4:0] " + section
    section = section.replace("[3:0][63:0]", "[255:0]").replace(
        "_GEN_1286[_GEN_624[_logic_1_io_found_idx]]", "_GEN_1286[{storeSize,6'b0}+:64]"
    )
    section += "\nwire _GEN_1132 = " + one(r"\b_GEN_1132\s*=\s*([^;]+);", unit) + ";"
    # Synchronous integer writeback and combinational floating response.
    start = unit.index("    io_core_iresp_0_REG_valid <=")
    block = unit[
        unit.rindex("always @(posedge clock)", 0, start) : unit.index(
            "    w1_valid <=", start
        )
    ]
    regs = one(
        r"always @\(posedge clock\) begin\s+(automatic logic [^;]+;\s+automatic logic [^;]+;\s+automatic logic [^;]+;\s+io_core_iresp_0_REG_bits_data\s*<=\s*[^;]+;)\s*end",
        block,
    )
    section += "\n" + regs.replace("automatic logic", "wire").replace(
        "io_core_iresp_0_REG_bits_data <=",
        "wire [63:0] io_core_iresp_0_REG_bits_data =",
    )
    section += (
        "\nwire io_core_iresp_0_REG_valid = "
        + reg(block, "io_core_iresp_0_REG_valid")
        + ";"
    )
    finals = unit[unit.index("  assign io_core_iresp_0_valid =") :]
    fields = {
        **{
            "io_dmem_" + r + k: w
            for r in ("resp_0_", "ll_resp_")
            for k, w in (
                ("valid", 1),
                ("bits_data", 64),
                ("bits_uop_uses_ldq", 1),
                ("bits_uop_uses_stq", 1),
            )
        },
        "w1_valid": 1,
        "send_iresp": 1,
        "send_fresp": 1,
        "io_core_brupdate_b1_mispredict_mask": 16,
        "iresp_0_bits_uop_br_mask": 16,
        "io_core_exception": 1,
        "wb_ldst_forward_valid_0": 1,
        "wb_ldst_forward_e_REG_uop_dst_rtype": 2,
        "wb_ldst_forward_e_REG_uop_mem_size": 2,
        "wb_ldst_forward_e_REG_uop_mem_signed": 1,
        "wb_ldst_forward_ld_addr_0": 40,
        "_GEN_1285": 64,
        "storeSize": 2,
    }
    outputs = {
        "io_dmem_ll_resp_ready": 1,
        **{
            f"io_core_{side}resp_0_{k}": w
            for side in "if"
            for k, w in (("valid", 1), ("bits_data", 64))
        },
    }
    body = "\n".join("assign " + k + " = " + equation(finals, k) + ";" for k in outputs)
    return cone("executeHW", fields, outputs, logic(section, fields, body))


def lsu(out):
    sv = (out / "BoomTile.sv").read_text()
    tile_links(sv)
    unit = module(sv, "LSU")
    return (
        (FORMAL / "LoadLSU.lean.in")
        .read_text()
        .replace("@logic@", age(sv, unit) + execution(unit))
    )
