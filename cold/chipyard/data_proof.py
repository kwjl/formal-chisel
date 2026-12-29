"""Extract BOOM v4 private data SRAM, store and accepted writeback read paths.

The emitted array_256x128 registers the enable/address and reads Memory
combinationally at that registered address. Thus the next output register
samples post-write data, even on an address collision. Disabled reads are X
and are left arbitrary. This describes the emitted RTL, not an SRAM macro.
"""

import re
from pathlib import Path

from fabric_proof import FORMAL, cone, equation
from permission_proof import check, logic, module, pins, reg


def net(width, name, expr=None):
    return f"wire [{width - 1}:0] {name}" + (f" = {expr};" if expr else ";")


def memory(sv, data):
    """Validate all eight bank bindings before projecting onto an arbitrary way."""
    arr = module(sv, "BoomDuplicatedDataArray")
    if arr.count("array_256x128 ") != 8 or arr.count("always") != 8:
        raise ValueError("unexpected data SRAM shape")
    check(data, {"clock": "clock"})
    for i in range(8):
        name, port = f"array_{i}_0_ext", f"io_resp_0_{i}"
        bank = pins(arr, "array_256x128", name)
        check(
            bank,
            {
                "R0_addr": "io_read_0_bits_addr[11:4]",
                "R0_en": "io_read_0_valid",
                "R0_clk": "clock",
                "R0_data": f"_{name}_R0_data",
                "W0_clk": "clock",
                "W0_addr": "io_write_bits_addr[11:4]",
                "W0_data": "io_write_bits_data",
                "W0_mask": "io_write_bits_wmask",
            },
        )
        check(data, {port: "_data_" + port})
        if (
            reg(arr, port + "_REG") != bank["R0_data"]
            or equation(arr, port) != port + "_REG"
        ):
            raise ValueError(f"disconnected SRAM response register {i}")
        yield bank["W0_en"]


def write(sv, dc, data):
    arb = pins(dc, "Arbiter2_L1DataWriteReq", "dataWriteArb")
    fields = {
        "valid": 1,
        "bits_way_en": 8,
        "bits_addr": 12,
        "bits_wmask": 2,
        "bits_data": 128,
    }
    refill = {k: "_mshrs_io_refill_" + k for k in fields if k != "bits_wmask"}
    check(
        pins(dc, "BoomMSHRFile", "mshrs"),
        {
            "io_refill_" + k: v
            for k, v in {**refill, "ready": "_dataWriteArb_io_in_1_ready"}.items()
        },
    )
    check(
        arb,
        {
            "io_in_1_ready": "_dataWriteArb_io_in_1_ready",
            **{"io_out_" + k: "_dataWriteArb_io_out_" + k for k in fields},
        },
    )
    inputs = dict(
        s3_valid=1,
        s3_way=8,
        s3_req_REG_addr=40,
        _amoalu_io_out=64,
        **{name: fields[k] for k, name in refill.items()},
        way=3,
        row=8,
        old=128,
    )
    body = []
    for i, keys in enumerate((fields, refill)):
        for k in keys:
            name = f"io_in_{i}_" + k
            body.append(net(fields[k], name, arb[name]))
    body += [net(w, "io_out_" + k) for k, w in fields.items()]
    body.append(module(sv, "Arbiter2_L1DataWriteReq"))
    for k, w in fields.items():
        body.append(
            net(w, "io_write_" + k, data["io_write_" + k].replace("_dataWriteArb_", ""))
        )
    enables = list(memory(sv, data))
    body.append(net(8, "enabled", "{" + ",".join(reversed(enables)) + "}"))
    body += [
        "wire W0_en = enabled[way];",
        "wire [7:0] W0_addr = io_write_bits_addr[11:4];",
        "wire [127:0] W0_data = io_write_bits_data;",
        "wire [1:0] W0_mask = io_write_bits_wmask;",
    ]
    mem = module(sv, "array_256x128")
    shape = re.fullmatch(
        r"varlogic\[127:0\]Memory\[0:255\];varlogic_R0_en_d0;varlogic\[7:0\]_R0_addr_d0;"
        r"always@\(posedgeR0_clk\)begin_R0_en_d0<=R0_en;_R0_addr_d0<=R0_addr;end"
        r"always@\(posedgeW0_clk\)begin"
        r"if\(([^;]+)\)Memory\[W0_addr\]\[32'h0\+:64\]<=([^;]+);"
        r"if\(([^;]+)\)Memory\[W0_addr\]\[32'h40\+:64\]<=([^;]+);end"
        r"assignR0_data=_R0_en_d0\?Memory\[_R0_addr_d0\]:128'bx;",
        re.sub(r"\s+", "", mem),
    )
    if not shape:
        raise ValueError("unexpected synchronous data SRAM")
    for half in range(2):
        guard, rhs = shape[1 + 2 * half], shape[2 + 2 * half]
        body.append(
            net(
                64,
                f"lane{half}",
                f"row == W0_addr && ({guard}) ? {rhs} : old[{half * 64}+:64]",
            )
        )
    body.append("assign post = {lane1,lane0};")
    return cone("writeHW", inputs, {"io_in_1_ready": 1, "post": 128}, "\n".join(body))


def read(sv, dc, data):
    arb = pins(dc, "Arbiter3_BoomL1DataReadReq", "dataReadArb")
    check(
        arb,
        {
            k: "_dataReadArb_" + k
            for k in (
                "io_out_bits_req_0_addr",
                "io_out_valid",
                "io_out_bits_valid_0",
                "io_in_1_ready",
                "io_in_2_ready",
            )
        },
    )
    wb = module(sv, "BoomWritebackUnit")
    check(
        pins(dc, "BoomWritebackUnit", "wb"),
        {
            "clock": "clock",
            "io_data_resp": "wb_io_data_resp",
            "io_data_req_ready": "wb_io_data_req_ready",
            "io_meta_read_ready": "wb_io_data_req_ready",
            **{
                k: "_wb_" + k
                for k in (
                    "io_meta_read_valid",
                    "io_data_req_valid",
                    "io_data_req_bits_addr",
                    "io_data_req_bits_way_en",
                )
            },
        },
    )
    inputs = {
        "req_idx": 6,
        "data_req_cnt": 3,
        "req_way_en": 8,
        "io_data_req_valid_0": 1,
        "_metaReadArb_io_in_2_ready": 1,
        "_mshrs_io_replay_valid": 1,
        "_mshrs_io_replay_bits_addr": 40,
        "io_lsu_req_valid": 1,
        "io_lsu_req_bits_0_valid": 1,
        "io_lsu_req_bits_0_bits_addr": 40,
        "_mshrs_io_resp_valid": 1,
        "_metaReadArb_io_in_4_ready": 1,
        "prober_fire": 1,
        "_s0_type_T_1": 1,
        "s1_replay_way_en": 8,
        "s1_mshr_meta_read_way_en": 8,
        "ordinary": 8,
    }
    body = [
        net(w, "_wb_" + k, equation(wb, k))
        for k, w in {
            "io_meta_read_valid": 1,
            "io_data_req_valid": 1,
            "io_data_req_bits_addr": 12,
            "io_data_req_bits_way_en": 8,
        }.items()
    ]
    for i in range(3):
        for k, w in (("valid", 1), ("bits_req_0_addr", 12)):
            name = f"io_in_{i}_" + k
            body.append(net(w, name, arb[name]))
    body += [
        net(1, "io_in_2_bits_valid_0", arb["io_in_2_bits_valid_0"]),
        "wire io_out_valid, io_out_bits_valid_0, io_in_1_ready, io_in_2_ready;",
        "wire [11:0] io_out_bits_req_0_addr;",
        module(sv, "Arbiter3_BoomL1DataReadReq"),
        "wire _dataReadArb_io_in_1_ready = io_in_1_ready;",
        "wire _dataReadArb_io_in_2_ready = io_in_2_ready;",
    ]
    # Collapse only the pipeline delays. The data row and way selection are
    # both sampled on the second edge. Non-WB lookup branches are free cuts.
    way = reg(dc, "s2_tag_match_way_0")
    prefix, ordinary = way.rsplit("s1_mshr_meta_read_way_en", 1)
    if not re.fullmatch(r"\s*:\s*\{.*\}", ordinary, re.DOTALL):
        raise ValueError("unknown S2 data selection")
    way = prefix + "s1_mshr_meta_read_way_en : ordinary"
    body += [
        net(1, "ren", data["io_read_0_valid"].replace("_dataReadArb_", "")),
        net(12, "ra", data["io_read_0_bits_addr"].replace("_dataReadArb_", "")),
        logic(
            dc,
            inputs,
            net(3, "s1_type", reg(dc, "s1_type"))
            + "\nassign ready = wb_io_data_req_ready;",
        ),
        net(8, "s1_wb_way_en", reg(dc, "s1_wb_way_en")),
        f"assign ways = {way}; assign addr = ra[11:4]; assign enabled = ren;",
    ]
    return cone(
        "readHW",
        inputs,
        {"ready": 1, "enabled": 1, "addr": 8, "ways": 8},
        "\n".join(body),
    )


def select(dc):
    inputs = {
        "s2_tag_match_way_0": 8,
        **{f"_data_io_resp_0_{i}": 128 for i in range(8)},
    }
    return cone(
        "muxHW",
        inputs,
        {"value": 128},
        logic(dc, inputs, "assign value = wb_io_data_resp;"),
    )


def forwarding(dc):
    for dest, src in {
        "s4_req_addr": "s3_req_REG_addr",
        "s4_req_data": "_amoalu_io_out",
        "s4_valid": "s3_valid",
        "s5_req_addr": "s4_req_addr",
        "s5_req_data": "s4_req_data",
        "s5_valid": "s4_valid",
    }.items():
        if reg(dc, dest) != src:
            raise ValueError(f"incorrect store bypass register {dest}")
    inputs = {
        "s2_req_0_addr": 40,
        "wb_io_data_resp": 128,
        "s3_valid": 1,
        "s3_req_REG_addr": 40,
        "_amoalu_io_out": 64,
        "s4_valid": 1,
        "s4_req_addr": 40,
        "s4_req_data": 64,
        "s5_valid": 1,
        "s5_req_addr": 40,
        "s5_req_data": 64,
    }
    return cone(
        "forwardHW",
        inputs,
        {"value": 64},
        net(128, "word128", equation(dc, "size_dat_padded"))
        + "\nassign value = word128[63:0];",
    )


def store(sv, dc):
    pins_alu = pins(dc, "AMOALU", "amoalu")
    check(
        pins_alu,
        {
            "io_lhs": "s3_data_word[63:0]",
            "io_rhs": "amoalu_io_rhs_REG",
            "io_cmd": "s3_req_REG_uop_mem_cmd",
            "io_out": "_amoalu_io_out",
        },
    )
    for dest, src in {
        "s3_way": "s2_tag_match_way_0",
        "s3_req_REG_addr": "s2_req_0_addr",
        "s3_req_REG_uop_mem_cmd": "s2_req_0_uop_mem_cmd",
        "s3_req_REG_uop_mem_size": "s2_req_0_uop_mem_size",
        "amoalu_io_rhs_REG": "s2_req_0_data",
        "s3_data_word": "size_dat_padded",
    }.items():
        if reg(dc, dest) != src:
            raise ValueError(f"incorrect S3 register {dest}")
    inputs = {
        "s3_req_REG_addr": 40,
        "s3_req_REG_uop_mem_size": 2,
        "io_cmd": 5,
        "io_lhs": 64,
        "io_rhs": 64,
    }
    body = (
        logic(dc, inputs, net(8, "io_mask", pins_alu["io_mask"]))
        + "\n"
        + module(sv, "AMOALU")
    )
    return cone("storeHW", inputs, {"io_out": 64}, body)


def certificate(out: Path) -> str:
    sv = (out / "BoomTile.sv").read_text()
    dc = module(sv, "BoomNonBlockingDCache")
    data = pins(dc, "BoomDuplicatedDataArray", "data")
    defs = (
        write(sv, dc, data),
        read(sv, dc, data),
        select(dc),
        store(sv, dc),
        forwarding(dc),
    )
    return (FORMAL / "Data.lean.in").read_text().replace("-- CONES", "\n\n".join(defs))
