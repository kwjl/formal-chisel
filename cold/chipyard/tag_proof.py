"""BOOM v4 LSU kill history, two-edge metadata lookup and MSHR tag fanout."""

import re

from fabric_proof import FORMAL, cone, equation, one
from permission_proof import check, logic, module, pins, reg
from replay_proof import writers


def kill(lsu):
    # Each search term is qualified by a registered LSU request fire.
    # Expose the unrelated comparator bits independently, preserving the
    # 26 registered qualifiers and the final scalar kill equation.
    nets = ("_GEN_916", "_GEN_1124", "_GEN_1131", "io_dmem_s1_kill_0_0")
    body = ["wire dmem_req_fire_0 = " + scalar(lsu, "dmem_req_fire_0") + ";"]
    body.append("wire _GEN_916 = " + scalar(lsu, nets[0]) + ";")
    for name in [f"REG_{n}" for n in range(1, 27)] + ["io_dmem_s1_kill_0_REG"]:
        body.append(f"wire {name} = {reg(lsu, name)};")
    for name in nets[1:]:
        body.append(f"wire {name} = {scalar(lsu, name)};")
    body.append("assign killed = " + equation(lsu, "io_dmem_s1_kill_0") + ";")
    text = "\n".join(body)
    fields = {"io_dmem_req_ready": 1, "dmem_req_0_valid": 1, "s0_kills_0": 1}
    free = sorted(
        set(re.findall(r"\b[A-Za-z_]\w*\b", text))
        - set(re.findall(r"wire (\w+) =", text))
        - fields.keys()
        - {"wire", "assign", "killed"}
    )
    for name in free:
        if not re.search(r"\b(?:wire|var logic)\s+" + name + r"\s*[=;]", lsu):
            raise ValueError("unexpected kill input " + name)
    defs = [f"wire {name} = comparisons[{i}];" for i, name in enumerate(free)]
    fields["comparisons"] = len(free)
    return cone("killHW", fields, {"killed": 1}, "\n".join(defs + body)), len(free)


def scalar(sv, name):
    return one(r"^\s*wire\s+" + name + r"\s*=\s*([^;]+);", sv)


def valid(dc):
    # At S0 capture the incoming uop. Compute the S1 kill using next
    # cycle inputs, not the branch/exception signals of the first edge.
    inputs = {
        "io_lsu_req_ready_0": 1,
        "io_lsu_req_valid": 1,
        "_metaReadArb_io_in_1_ready": 1,
        "_prober_io_meta_read_valid": 1,
        "io_lsu_s1_kill_0": 1,
        "wb_fire": 1,
        "_s0_send_resp_or_nack_T_1": 1,
        "_s0_type_T_1": 1,
        "io_lsu_req_bits_0_valid": 1,
        "io_lsu_brupdate_b1_mispredict_mask": 16,
        "io_lsu_req_bits_0_bits_uop_br_mask": 16,
        "_mshrs_io_replay_bits_uop_br_mask": 16,
        "io_lsu_brupdate_b1_resolve_mask": 16,
        "io_lsu_req_bits_0_bits_uop_uses_ldq": 1,
        "_mshrs_io_replay_bits_uop_uses_ldq": 1,
        "io_lsu_req_bits_0_bits_uop_uses_stq": 1,
        "_mshrs_io_replay_bits_uop_uses_stq": 1,
        "io_lsu_exception": 1,
        "s2_store_failed": 1,
        "s1_mispredict": 16,
        "s1_exception": 1,
        "s1_failed": 1,
        "s1_type": 3,
        "s1_valid_REG": 1,
        "reset": 1,
    }
    update = writers(dc, {"s1_valid_REG": 1})
    body = ["logic n_s1_valid_REG;", update]
    for name, width in (("br_mask", 16), ("uses_ldq", 1), ("uses_stq", 1)):
        n = "s1_req_0_uop_" + name
        body.append(f"wire [{width - 1}:0] {n} = {reg(dc, n)};")
    rhs = reg(dc, "s2_valid_REG")
    for src, dst in [
        ("io_lsu_brupdate_b1_mispredict_mask", "s1_mispredict"),
        ("io_lsu_exception", "s1_exception"),
        ("s2_store_failed", "s1_failed"),
        ("s1_valid_REG", "n_s1_valid_REG"),
    ]:
        rhs = rhs.replace(src, dst)
    body.append("assign valid = " + rhs + ";")
    return cone(
        "validHW", inputs, {"valid": 1}, logic(dc, inputs, "\n".join(body))
    ).replace("(i23 :", "(_i23 :")


def modules(out):
    sv = (out / "BoomTile.sv").read_text()
    tile = module(sv, "BoomTile")
    dc = module(sv, "BoomNonBlockingDCache")
    lsu = module(sv, "LSU")
    links = {
        "req_valid": "_lsu_io_dmem_req_valid",
        "req_ready": "_dcache_io_lsu_req_ready",
        "s1_kill_0": "_lsu_io_dmem_s1_kill_0",
    }
    for typ, name, port in (
        ("BoomNonBlockingDCache", "dcache", "io_lsu_"),
        ("LSU", "lsu", "io_dmem_"),
    ):
        check(
            pins(tile, typ, name),
            {
                "clock": "clock",
                "reset": "reset",
                **{port + k: v for k, v in links.items()},
            },
        )
    if (
        equation(lsu, "io_dmem_req_valid") != "dmem_req_0_valid"
        or equation(dc, "io_lsu_req_ready") != "io_lsu_req_ready_0"
    ):
        raise ValueError("changed BOOM LSU request handshake")
    mf = module(sv, "BoomMSHRFile")
    for j in range(4):
        check(
            pins(mf, "BoomMSHR", f"mshrs_{j}"),
            {"io_req_tag_match": "io_req_0_bits_tag_match"},
        )
    mp = pins(dc, "BoomMSHRFile", "mshrs")
    mask = {"s2_tag_match_way_0": 8}
    match = cone(
        "matchHW",
        mask,
        {"hit": 1},
        logic(dc, mask, "assign hit = " + mp["io_req_0_bits_tag_match"] + ";"),
    )
    guard, width = kill(lsu)
    src = (FORMAL / "Tag.lean.in").read_text()
    bits, proof = src.split("-- module Tag\n")
    return {
        "TagBits.lean": bits.replace(
            "@logic@", "noncomputable " + guard + valid(dc) + match
        ).replace("@width@", str(width)),
        "Tag.lean": proof,
        "TagLoad.lean": (FORMAL / "TagLoad.lean.in").read_text(),
    }
