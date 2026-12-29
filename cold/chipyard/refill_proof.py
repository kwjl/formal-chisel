"""Follow GrantData through the four BOOM line buffers and the refill arbiter."""

import re

from fabric_proof import FORMAL, cone, equation, one
from permission_proof import check, logic, module, pins
from probe_proof import module as ports
from replay_proof import writers


def lane(file, n, table):
    prefix = f"_mshrs_{n}_io_"
    check(
        pins(file, "BoomMSHR", f"mshrs_{n}"),
        {
            "io_mem_grant_bits_data": "io_mem_grant_bits_data",
            "io_lb_resp": table + "[" + prefix + "lb_read_offset]",
            "io_refill_ready": f"_refill_arb_io_in_{n}_ready",
            **{
                "io_" + key: prefix + key
                for key in (
                    "lb_read_offset",
                    "lb_write_valid",
                    "lb_write_bits_offset",
                    "lb_write_bits_data",
                    "refill_valid",
                    "refill_bits_addr",
                    "refill_bits_way_en",
                    "refill_bits_data",
                )
            },
        },
    )
    cells = [f"lb_{n}_{k}" for k in range(4)]
    packed = one(r"wire\s+\[3:0\]\[127:0\]\s+" + table + r"\s*=\s*([^;]+);", file)
    if (
        re.sub(r"\s+", "", packed)
        != "{" + ",".join("{" + v + "}" for v in reversed(cells)) + "}"
    ):
        raise ValueError("changed packed refill read")
    regs = dict.fromkeys(cells, 128)
    comb = writers(file, regs).replace(prefix + "lb_write_", "lb_")
    for k, key in enumerate(cells):
        comb = comb.replace(key, f"v{k}")
    return comb


def certificate(out):
    sv = (out / "BoomTile.sv").read_text()
    dc = module(sv, "BoomNonBlockingDCache")
    check(
        pins(dc, "BoomMSHRFile", "mshrs"),
        {"io_mem_grant_bits_data": "auto_out_d_bits_data"},
    )
    ms, file = module(sv, "BoomMSHR"), module(sv, "BoomMSHRFile")
    replicas = {
        lane(file, n, t) for n, t in enumerate(("_GEN", "_GEN_1", "_GEN_3", "_GEN_6"))
    }
    if len(replicas) != 1:
        raise ValueError("nonuniform line buffer writer")
    inputs = {
        "state": 5,
        "reset": 1,
        "r_counter": 8,
        "io_mem_grant_valid": 1,
        "io_mem_grant_bits_opcode": 3,
        "io_mem_grant_bits_size": 4,
        "io_mem_grant_bits_data": 128,
        "req_addr": 40,
        "req_way_en": 8,
        "refill_ctr": 2,
        "_rpq_io_deq_bits_addr": 40,
        "v0": 128,
        "v1": 128,
        "v2": 128,
        "v3": 128,
    }
    outputs = {
        "n_r_counter": 8,
        "n_v0": 128,
        "n_v1": 128,
        "n_v2": 128,
        "n_v3": 128,
        "valid": 1,
        "addr": 12,
        "ways": 8,
        "data": 128,
    }
    lines = []
    for key, width in (("valid", 1), ("bits_offset", 2), ("bits_data", 128)):
        lines.append(
            f"wire [{width - 1}:0] lb_{key} = "
            + equation(ms, "io_lb_write_" + key)
            + ";"
        )
    lines.append("wire [1:0] off = " + equation(ms, "io_lb_read_offset") + ";")
    # The packed-vector order and the two-bit dynamic selector are
    # checked above. Lower this read to a mux instead of a 512-bit shift.
    lines.append(
        "wire [127:0] io_lb_resp = off[0] ? (off[1] ? v3 : v1) : (off[1] ? v2 : v0);"
    )
    for key, pin in (
        ("valid", "valid"),
        ("addr", "bits_addr"),
        ("ways", "bits_way_en"),
        ("data", "bits_data"),
    ):
        lines.append(f"assign {key} = " + equation(ms, "io_refill_" + pin) + ";")
    lines.extend([writers(ms, {"r_counter": 8}), replicas.pop()])
    unit = cone("lineHW", inputs, outputs, logic(ms, inputs, "\n".join(lines)))
    name = "Arbiter4_L1DataWriteReq"
    i, o, body = ports(sv, name)
    routes = {}
    for key in i | o:
        if key.startswith("io_out_"):
            routes[key] = "io_refill_" + key[7:]
        else:
            idx, field = key[6], key[8:]
            routes[key] = (
                f"_refill_arb_io_in_{idx}_ready"
                if field == "ready"
                else f"_mshrs_{idx}_io_refill_" + field
            )
    check(pins(file, name, "refill_arb"), routes)
    arb = cone("arbHW", i, o, body)
    return (FORMAL / "Refill.lean.in").read_text().replace("@logic@", unit + arb)
