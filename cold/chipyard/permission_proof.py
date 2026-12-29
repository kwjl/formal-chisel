"""Extract private BOOM L1 permission logic from the *emitted* BoomTile.

Project the single-port tag RAM on an arbitrary row. Eight disjoint write
slices read only Q and input expressions. Registered reads are modeled at
their valid response cycle (disabled/X data is not asserted). The S1/S2
cone follows the corresponding Q values, without treating the pipeline as
combinational. No claim is made about data RAM or replay correctness.
"""

import re
from pathlib import Path

from fabric_proof import FORMAL, cone, equation, one

FIELDS = {
    "valid": 1,
    "bits_idx": 6,
    "bits_way_en": 8,
    "bits_data_coh_state": 2,
    "bits_data_tag": 20,
}


def module(sv, name):
    key = "\nmodule " + name + "("
    if sv.count(key) != 1:
        raise ValueError(f"expected one {name} in BoomTile.sv")
    start = sv.index(key) + len(key)
    return (
        re.sub(r"//[^\n]*", "", sv[start : sv.index("endmodule", start)])
        .split(");", 1)[1]
        .strip()
    )


def pins(body, kind, name):
    text = one(r"^  " + kind + r"\s+" + name + r"\s*\(([^;]*)\);", "\n  " + body)
    pairs = re.findall(r"\.(\w+)\s*\((.*?)\)\s*(?:,|$)", text, re.DOTALL)
    if len(pairs) != len(dict(pairs)):
        raise ValueError(f"duplicate connection on {kind} {name}")
    return dict(pairs)


def check(actual, expected):
    for port, expr in expected.items():
        if actual.get(port) != expr:
            raise ValueError(f"expected .{port}({expr}), got {actual.get(port)}")


def signals(prefix):
    return {prefix + k: w for k, w in FIELDS.items()}


def arbiter(sv, parent, sources, name, sink, ready):
    n = len(sources)
    kind = f"Arbiter{n}_L1MetaWriteReq"
    arb = pins(parent, kind, name)
    check(arb, {"io_out_ready": ready, **{"io_out_" + k: sink + k for k in FIELDS}})
    for i, (typ, inst) in enumerate(sources):
        src = pins(parent, typ, inst)
        connected = {k: f"_{inst}_io_meta_write_{k}" for k in FIELDS}
        connected["ready"] = f"_{name}_io_in_{i}_ready"
        check(
            src,
            {
                "clock": "clock",
                "reset": "reset",
                **{"io_meta_write_" + k: v for k, v in connected.items()},
            },
        )
        check(arb, {f"io_in_{i}_" + k: v for k, v in connected.items()})
    return module(sv, kind), {
        k: w for i in range(n) for k, w in signals(f"io_in_{i}_").items()
    }


def mshr_arb(sv):
    body, inputs = arbiter(
        sv,
        module(sv, "BoomMSHRFile"),
        [("BoomMSHR", f"mshrs_{i}") for i in range(4)],
        "meta_write_arb",
        "io_meta_write_",
        "io_meta_write_ready",
    )
    outputs = {f"io_in_{i}_ready": 1 for i in range(4)}
    return cone(
        "selectHW",
        {**inputs, "io_out_ready": 1},
        {**outputs, **signals("io_out_")},
        body,
    )


def metadata(sv, dc, meta):
    arb, inputs = arbiter(
        sv,
        dc,
        [("BoomMSHRFile", "mshrs"), ("BoomProbeUnit", "prober")],
        "metaWriteArb",
        "_metaWriteArb_io_out_",
        "_meta_0_io_write_ready",
    )
    mp = pins(dc, "L1MetadataArray", "meta_0")
    check(
        mp,
        {
            "clock": "clock",
            "reset": "reset",
            "io_write_ready": "_meta_0_io_write_ready",
            "io_read_ready": "_meta_0_io_read_ready",
            "io_read_valid": "_metaReadArb_io_out_valid",
            "io_read_bits_idx": "_metaReadArb_io_out_bits_req_0_idx",
            **{
                f"io_resp_{i}_{k}": f"_meta_0_io_resp_{i}_{k}"
                for i in range(8)
                for k in ("tag", "coh_state")
            },
        },
    )
    ram = pins(meta, "tag_array_64x176", "tag_array_ext")
    check(ram, {"RW0_clk": "clock", "RW0_rdata": "_tag_array_ext_RW0_rdata"})
    body = [
        "wire io_write_ready = "
        + equation(meta, "io_write_ready")
        + "; wire io_out_ready = io_write_ready;"
    ]
    body += [f"wire [{w - 1}:0] io_out_{k};" for k, w in FIELDS.items()]
    body.append(arb)
    for k, w in FIELDS.items():
        rhs = mp["io_write_" + k].replace("_meta_0_", "").replace("_metaWriteArb_", "")
        body.append(f"wire [{w - 1}:0] io_write_{k} = {rhs};")
    if meta.count("always") != 1:
        raise ValueError("unexpected metadata state")
    decl, clocked = meta.split("always @(posedge clock)")
    decl = one(r"(.*)var logic\s+\[6:0\]\s+rst_cnt;(.+)", decl)
    body.extend(decl)
    update = clocked.split("tag_array_64x176")[0].replace("rst_cnt <=", "countD =")
    body.append("always_comb begin countD = rst_cnt; " + update + " end")
    body.append("assign io_read_ready = " + equation(meta, "io_read_ready") + ";")
    for k, w in {"addr": 6, "en": 1, "wmode": 1, "wdata": 176, "wmask": 8}.items():
        body.append(f"wire [{w - 1}:0] RW0_{k} = {ram['RW0_' + k]};")

    # Reject any extra memory process, read bypass, or overlapping slice.
    mem = module(sv, "tag_array_64x176")
    header, *writers = mem.split("always @(posedge RW0_clk)")

    def compact(s):
        return re.sub(r"\s+", "", s)

    if (
        len(writers) != 9
        or compact(header + writers[0])
        != compact("""
       var logic [175:0] Memory[0:63]; var logic [5:0] _RW0_raddr_d0;
       var logic _RW0_ren_d0; var logic _RW0_rmode_d0;
       begin _RW0_raddr_d0 <= RW0_addr; _RW0_ren_d0 <= RW0_en; _RW0_rmode_d0 <= RW0_wmode; end""")
    ):
        raise ValueError("unknown synchronous tag memory")
    read = "assign RW0_rdata = _RW0_ren_d0 & ~_RW0_rmode_d0 ? Memory[_RW0_raddr_d0] : 176'bx;"
    if not mem.endswith(read):
        raise ValueError("unknown tag memory read")
    writers[-1] = writers[-1][: -len(read)]
    body.append("assign readAddr = RW0_addr; assign readValid = RW0_en & ~RW0_wmode;")
    for i, writer in enumerate(writers[1:]):
        m = re.fullmatch(
            r"\s*begin\s+if\s*\(([^;]+)\)\s*Memory\[RW0_addr\]"
            r"\[32'h([A-F0-9]+) \+: 22\] <= (RW0_wdata\[\d+:\d+\]);\s*end\s*",
            writer,
        )
        if not m or int(m[2], 16) != i * 22:
            raise ValueError(f"unsupported tag memory write {i}")
        # Assign the disjoint slices in parallel. Serializing eight partial
        # updates into one 176-bit temporary expands the bit-blaster DAG.
        lane = f"[{22 * i} +: 22]"
        body.append(
            f"wire [21:0] next_{i} = row == RW0_addr && ({m[1]}) ? {m[3]} : old{lane};"
        )
    body.append(
        "assign updated = {" + ",".join(f"next_{i}" for i in reversed(range(8))) + "};"
    )
    inputs.update(
        old=176, row=6, reset=1, io_read_valid=1, io_read_bits_idx=6, rst_cnt=7
    )
    outputs = {
        "countD": 7,
        "io_in_0_ready": 1,
        "io_in_1_ready": 1,
        "io_read_ready": 1,
        "readValid": 1,
        "readAddr": 6,
        "updated": 176,
    }
    return cone("metadataHW", inputs, outputs, "\n".join(body))


def logic(sv, inputs, body):
    """Transitive wire/assign fanin in dependency order. CIRCT rejects dangling nets."""
    # Index split declarations once. Searching the entire cache body
    # for every scalar assignment made this projection quadratic.
    widths = {}
    for width, name in re.findall(r"\bwire\s+((?:\[\d+:0\])+)\s+(\w+)\s*;", sv):
        if name in widths:
            raise ValueError(f"multiple declarations of {name}")
        widths[name] = width
    nets = {}
    for width, name, rhs in re.findall(
        r"^\s*(?:wire|assign)\s+((?:\[\d+:0\])*)\s*(\w+)\s*=\s*([^;]+);",
        sv,
        re.MULTILINE,
    ):
        width = width or widths.get(name, "")
        if name in nets:
            raise ValueError(f"multiple assignments to {name}")
        nets[name] = (width, rhs)
    used, lines = set(inputs), []

    def follow(text):
        for n in re.findall(r"\b\w+\b", text):
            if n in used or n not in nets:
                continue
            used.add(n)
            w, rhs = nets[n]
            follow(rhs)
            lines.append(f"wire {w} {n} = {rhs};")

    follow(body)
    body = "\n".join(lines) + "\n" + body
    # Lower packed [15:0][1:0] permission LUTs as 32-bit dynamic part selects.
    for lut in re.findall(r"\[15:0\]\[1:0\]\s+(\w+)", body):
        body = re.sub(r"\b" + lut + r"\[(\w+)\]", lut + r"[{\1,1'b0} +: 2]", body)
    return body.replace("[15:0][1:0]", "[31:0]")


def install(ms):
    inputs = {"state": 5, "new_coh_state": 2, "req_addr": 40, "req_way_en": 8}
    body = "\n".join(f"assign {k} = io_meta_write_{k};" for k in FIELDS)
    # Assign statements for output ports inherit their port widths.
    for k, w in FIELDS.items():
        name = "io_meta_write_" + k
        ms = ms.replace("assign " + name + " =", f"wire [{w - 1}:0] {name} =")
    return cone("installHW", inputs, FIELDS, logic(ms, inputs, body))


def grant(ms):
    inputs = {
        "reset": 1,
        "state": 5,
        "new_coh_state": 2,
        "req_uop_mem_cmd": 5,
        "io_mem_grant_valid": 1,
        "io_mem_grant_bits_opcode": 3,
        "io_mem_grant_bits_size": 4,
        "io_mem_grant_bits_param": 2,
        "r_counter": 8,
        "io_req_uop_mem_cmd": 5,
        "io_req_old_meta_coh_state": 2,
        "io_req_tag_match": 1,
        "io_req_pri_val": 1,
        "io_req_sec_val": 1,
        "io_req_sec_rdy_0": 1,
        "io_clear_prefetch": 1,
        "_rpq_io_deq_bits_uop_mem_cmd": 5,
        "io_replay_ready": 1,
        "_rpq_io_deq_valid": 1,
    }
    blocks = ms.split("always @(posedge clock)")
    (block,) = [b for b in blocks if "new_coh_state <=" in b]
    if block.strip().split()[:2] != ["begin", "if"] or not block.strip().endswith(
        "end"
    ):
        raise ValueError("unsupported MSHR permission register")
    body = (
        "always_comb begin newD = new_coh_state;\n"
        + block.replace("new_coh_state <=", "newD =")
        + "\nend\nassign done = refill_done;"
    )
    return cone("grantHW", inputs, {"done": 1, "newD": 2}, logic(ms, inputs, body))


def reg(sv, name):
    if len(re.findall(r"\b" + name + r"\s*<=", sv)) != 1:
        raise ValueError(f"unexpected writer of {name}")
    return one(r"always @\(posedge clock\)\s+" + name + r"\s*<=\s*([^;]+);", sv)


def read_arb(sv, dc):
    kind = "Arbiter6_BoomL1MetaReadReq"
    arb = pins(dc, kind, "metaReadArb")
    check(
        arb,
        {
            "io_out_ready": "_meta_0_io_read_ready",
            "io_out_valid": "_metaReadArb_io_out_valid",
            "io_out_bits_req_0_idx": "_metaReadArb_io_out_bits_req_0_idx",
            **{f"io_in_{i}_ready": f"_metaReadArb_io_in_{i}_ready" for i in range(5)},
        },
    )
    check(
        pins(dc, "BoomProbeUnit", "prober"),
        {
            "io_meta_read_ready": "_metaReadArb_io_in_1_ready",
            "io_way_en": "s2_tag_match_way_0",
            **{
                "io_meta_read_" + k: "_prober_io_meta_read_" + k
                for k in ("valid", "bits_idx", "bits_tag")
            },
        },
    )
    inputs = {
        "io_out_ready": 1,
        "_mshrs_io_replay_valid": 1,
        "_mshrs_io_replay_bits_addr": 40,
        "_prober_io_meta_read_valid": 1,
        "_prober_io_meta_read_bits_idx": 6,
        "_prober_io_meta_read_bits_tag": 20,
        "_wb_io_meta_read_valid": 1,
        "_wb_io_meta_read_bits_idx": 6,
        "_wb_io_meta_read_bits_tag": 20,
        "_wb_io_data_req_valid": 1,
        "_wb_io_data_req_bits_addr": 12,
        "_mshrs_io_meta_read_valid": 1,
        "_mshrs_io_meta_read_bits_idx": 6,
        "_mshrs_io_meta_read_bits_tag": 20,
        "io_lsu_req_valid": 1,
        "io_lsu_req_bits_0_bits_addr": 40,
        "_mshrs_io_resp_valid": 1,
        "_dataReadArb_io_in_1_ready": 1,
        "_dataReadArb_io_in_2_ready": 1,
    }
    body = []
    for i in range(5):
        stem = f"io_in_{i}_"
        for suffix, width in (("valid", 1), ("bits_req_0_idx", 6)):
            body.append(f"wire [{width - 1}:0] {stem}{suffix} = {arb[stem + suffix]};")
        body.append("wire " + stem + "ready;")
    body.append(module(sv, kind))
    for i in range(5):
        body.append(f"wire _metaReadArb_io_in_{i}_ready = io_in_{i}_ready;")
    body.append(
        logic(
            dc,
            inputs,
            "assign probeReady = io_in_1_ready; assign lsuReady = io_lsu_req_ready;"
            + "assign kindD = "
            + reg(dc, "s1_type")
            + ";"
            + "assign addrD = "
            + reg(dc, "s1_req_0_addr")
            + ";",
        )
    )
    return cone(
        "readHW",
        inputs,
        {
            "probeReady": 1,
            "lsuReady": 1,
            "io_out_valid": 1,
            "io_out_bits_req_0_idx": 6,
            "kindD": 3,
            "addrD": 40,
        },
        "\n".join(body),
    )


def lookup(dc, meta):
    inputs = {
        "_tag_array_ext_RW0_rdata": 176,
        "s1_req_0_addr": 40,
        "s1_type": 3,
        "s1_replay_way_en": 8,
        "s1_wb_way_en": 8,
        "s1_mshr_meta_read_way_en": 8,
    }
    body = []
    for i in range(8):
        for field, width in (("tag", 20), ("coh_state", 2)):
            name = f"io_resp_{i}_{field}"
            body.append(
                f"wire [{width - 1}:0] _meta_0_{name} = {equation(meta, name)};"
            )
        key = "s2_hit_state_REG" + (f"_{i}" if i else "") + "_state"
        body.append(f"wire [1:0] {key} = {reg(dc, key)};")
    body.append("assign s2_tag_match_way_0 = " + reg(dc, "s2_tag_match_way_0") + ";")
    body.append("assign s2_type = " + reg(dc, "s2_type") + ";")
    body.append(
        "assign stateOut = "
        + one(r"wire\s+\[1:0\]\s+prober_io_block_state_state =\s*([^;]+);", dc)
        + ";"
    )
    check(
        pins(dc, "BoomProbeUnit", "prober"),
        {"io_block_state_state": "prober_io_block_state_state"},
    )
    return cone(
        "lookupHW",
        inputs,
        {"s2_tag_match_way_0": 8, "s2_type": 3, "stateOut": 2},
        "\n".join(body),
    )


def gates(dc):
    inputs = {
        "s2_tag_match_way_0": 8,
        "s2_type": 3,
        "prober_io_block_state_state": 2,
        "s2_req_0_uop_mem_cmd": 5,
        "_mshrs_io_block_hit_0": 1,
        "s2_valid_REG": 1,
        "s2_sc_fail": 1,
        "s2_send_nack_0": 1,
        "s2_send_resp_REG": 1,
        "s2_nack_hit_0": 1,
        "_mshrs_io_secondary_miss_0": 1,
    }
    body = (
        "assign hit = s2_hit_0; assign store = "
        + reg(dc, "s3_valid")
        + "; assign response = s2_send_resp_0;"
    )
    return cone(
        "gatesHW",
        inputs,
        {"hit": 1, "store": 1, "response": 1},
        logic(dc, inputs, body),
    )


def certificate(out: Path) -> str:
    """Generate the standalone theorem file from this product's BOOM v4 tile."""
    sv = (out / "BoomTile.sv").read_text()
    dc, meta, ms = (
        module(sv, name)
        for name in ("BoomNonBlockingDCache", "L1MetadataArray", "BoomMSHR")
    )
    defs = [
        mshr_arb(sv),
        metadata(sv, dc, meta),
        install(ms),
        grant(ms),
        read_arb(sv, dc),
        lookup(dc, meta),
        gates(dc),
    ]
    return (
        (FORMAL / "Permission.lean.in")
        .read_text()
        .replace("-- CONES", "\n\n".join(defs))
    )
