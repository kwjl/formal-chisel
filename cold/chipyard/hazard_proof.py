"""BOOM v4 probe interlock and four-way MSHR admission from emitted RTL."""

import re

from fabric_proof import FORMAL, cone, equation
from permission_proof import check, logic, module, pins, reg, writers


def _struct(name, fields):
    return f"\nstructure {name} where\n" + "".join(
        f"  {k} : BitVec {w}\n" for k, w in fields.items()
    )


def _emit(stem, regs, inputs, outputs, body):
    allout = {"n_" + k: w for k, w in regs.items()} | outputs
    # Specialize the extractor's tuple to state and output records. The
    # HW/comb grammar emits comma-free scalar expressions. Stop if that
    # contract changes. Avoid reducing O(n²) nested Prod.snd projections
    # in each proof, and slice away SSA nodes outside each result's cone.
    source = cone(stem.lower() + "HW", regs | inputs, allout, body)
    _, *bindings, result = source.splitlines()
    fields = result.removeprefix("  (").removesuffix(")").split(", ")
    if (
        len(fields) != len(allout)
        or not result.startswith("  (")
        or not result.endswith(")")
    ):
        raise ValueError("unexpected private HW output tuple")
    args = ["s." + k for k in regs] + ["i." + k for k in inputs]
    logic = (
        _struct(stem + "State", regs)
        + _struct(stem + "Inputs", inputs)
        + _struct(stem + "Outputs", outputs)
    )
    for name, values, kind in (
        ("Step", fields[: len(regs)], "State"),
        ("Out", fields[len(regs) :], "Outputs"),
    ):
        used = set(re.findall(r"\bv\d+\b", " ".join(values)))
        live = []
        for b in reversed(bindings):
            m = re.fullmatch(r"  let (v\d+) := (.+)", b)
            if not m:
                raise ValueError("unexpected private HW expression")
            if m[1] in used:
                live.append(b)
                used.update(re.findall(r"\bv\d+\b", m[2]))
        expr = "\n".join(reversed(live)) + "\n  ⟨" + ", ".join(values) + "⟩\n"
        expr = re.sub(r"\bi(\d+)\b", lambda m: args[int(m[1])], expr)
        pin = "i" if "i." in expr else "_i"
        logic += (
            f"\ndef {stem.lower() + name} (s : {stem}State) ({pin} : {stem}Inputs) : {stem}{kind} :=\n"
            + expr
        )
    return logic


def controller(ms):
    # All decisions unrelated to the hazard are free inputs. For example
    # a secondary store may hit or miss, and any drain condition may fire.
    regs = {
        "state": 5,
        "req_addr": 40,
        "r_counter": 8,
        "grantack_valid": 1,
        "grant_had_data": 1,
        "finish_to_prefetch": 1,
        "meta_hazard": 2,
    }
    inputs = {
        "reset": 1,
        "io_req_pri_val": 1,
        "io_req_addr": 40,
        "io_prober_state_valid": 1,
        "io_prober_state_bits": 40,
        "io_mem_grant_valid": 1,
        "io_mem_grant_bits_opcode": 3,
        "io_mem_grant_bits_size": 4,
        "io_mem_acquire_ready": 1,
        "io_meta_read_ready": 1,
        "io_meta_write_ready": 1,
        "io_meta_resp_valid": 1,
        "io_meta_resp_bits_coh_state": 2,
        "io_mem_finish_ready": 1,
        "io_wb_req_ready": 1,
        "io_wb_resp": 1,
        "refill_ctr": 2,
        "io_req_tag_match": 1,
        "state_is_hit": 1,
        "state_is_hit_1": 1,
        "is_hit_1": 1,
        "_rpq_io_empty": 1,
        "_rpq_io_deq_valid": 1,
        "rpq_io_enq_valid": 1,
        "drain_load": 1,
        "_GEN_13": 1,
        "_GEN_14": 1,
        "_GEN_15": 1,
        "_GEN_24": 1,
        "_GEN_41": 1,
        "_rpq_io_enq_valid_T_1": 1,
    }
    outputs = {"valid": 1, "idx": 6, "ready": 1, "write": 1}
    # grant_had_data is the only single-line clock without a begin/end.
    rhs = reg(ms, "grant_had_data")
    body = writers(ms, {k: v for k, v in regs.items() if k != "grant_had_data"})
    body += f"assign n_grant_had_data = {rhs};\n"
    for name, pin in zip(
        outputs, ["idx_valid", "idx_bits", "probe_rdy", "meta_write_valid"], strict=True
    ):
        body += f"assign {name} = {equation(ms, 'io_' + pin)};\n"
    return _emit("H", regs, inputs, outputs, logic(ms, regs | inputs, body))


def routes(mf, dc):
    check(
        pins(dc, "BoomProbeUnit", "prober"),
        {
            "io_mshr_rdy": "_mshrs_io_probe_rdy",
            "io_state_valid": "_prober_io_state_valid",
            "io_state_bits": "_prober_io_state_bits",
            "io_req_ready": "_prober_io_req_ready",
            "io_meta_write_bits_idx": "_prober_io_meta_write_bits_idx",
        },
    )
    fp = pins(dc, "BoomMSHRFile", "mshrs")
    check(
        fp,
        {
            "io_req_0_valid": "mshrs_io_req_0_valid",
            "io_req_0_bits_addr": "s2_req_0_addr",
            "io_prober_state_valid": "_prober_io_state_valid",
            "io_prober_state_bits": "_prober_io_state_bits",
            "io_probe_rdy": "_mshrs_io_probe_rdy",
        },
    )
    inputs = {
        "s2_type": 3,
        "s2_valid_REG": 1,
        "s1_req_0_addr": 40,
        "_prober_io_meta_write_bits_idx": 6,
        "_prober_io_req_ready": 1,
        "s2_hit_0": 1,
        "s2_nack_victim_0": 1,
        "s2_nack_wb_0": 1,
        "io_lsu_exception": 1,
        "s2_req_0_uop_uses_ldq": 1,
        "s2_req_0_uop_mem_cmd": 5,
    }
    code = f"""assign isProbe = {fp["io_req_is_probe_0"]};
assign addr = {reg(dc, "s2_req_0_addr")};
assign req = {equation(dc, "mshrs_io_req_0_valid")};"""
    # Substitute the actual delayed nack register D. Address and nack
    # are sampled at the same prior clock edge.
    code = code.replace("s2_nack_hit_0", "(" + reg(dc, "s2_nack_hit_0") + ")")
    path = cone(
        "requestHW",
        inputs,
        {"isProbe": 1, "addr": 40, "req": 1},
        logic(dc, inputs, code),
    )
    inputs = {
        "io_req_0_valid": 1,
        "io_req_0_bits_addr": 40,
        "io_req_is_probe_0": 1,
        "mshr_alloc_idx_REG": 2,
        "sdq_rdy": 1,
    }
    code = "assign ready = " + equation(mf, "io_probe_rdy") + ";\n"
    for j in range(4):
        signals = {
            k: f"_mshrs_{j}_io_{k}" for k in ["idx_valid", "idx_bits", "probe_rdy"]
        }
        for k, w in zip(signals.values(), [1, 6, 1], strict=True):
            inputs[k] = w
        mp = pins(mf, "BoomMSHR", f"mshrs_{j}")
        check(
            mp,
            {
                "io_req_addr": "io_req_0_bits_addr",
                "io_prober_state_valid": "io_prober_state_valid",
                "io_prober_state_bits": "io_prober_state_bits",
                **{"io_" + k: v for k, v in signals.items()},
            },
        )
        code += f"assign p{j} = {mp['io_req_pri_val']};\n"
    return path + cone(
        "fileHW",
        inputs,
        {"ready": 1, "p0": 1, "p1": 1, "p2": 1, "p3": 1},
        logic(mf, inputs, code),
    )


def access(dc):
    # Separate cones at S0, S1 and S2. The kill and speculation terms
    # are unconstrained on every clock. They can only suppress a request.
    fields = {
        "_s1_valid_T_8": 1,
        "io_lsu_req_bits_0_valid": 1,
        "reset": 1,
        "_s0_send_resp_or_nack_T_1": 1,
        "wb_fire": 1,
        "prober_fire": 1,
        "_s0_type_T_1": 1,
        "io_lsu_brupdate_b1_mispredict_mask": 16,
        "s0_req_0_uop_br_mask": 16,
        "io_lsu_exception": 1,
        "s0_req_0_uop_uses_ldq": 1,
        "s2_store_failed": 1,
        "s0_req_0_uop_uses_stq": 1,
        "_mshrs_io_replay_bits_uop_mem_cmd": 5,
        "s1_valid_REG": 1,
    }
    body = (
        writers(dc, {"s1_valid_REG": 1})
        + f"""
assign kind = {reg(dc, "s1_type")};
assign send = {reg(dc, "s1_send_resp_or_nack_0")};"""
    )
    a = cone(
        "firstHW",
        fields,
        {"n_s1_valid_REG": 1, "kind": 3, "send": 1},
        logic(dc, fields, body),
    )
    fields = {
        "s1_valid_REG": 1,
        "s1_type": 3,
        "s1_send_resp_or_nack_0": 1,
        "io_lsu_s1_kill_0": 1,
        "io_lsu_brupdate_b1_mispredict_mask": 16,
        "s1_req_0_uop_br_mask": 16,
        "io_lsu_exception": 1,
        "s1_req_0_uop_uses_ldq": 1,
        "s2_store_failed": 1,
        "s1_req_0_uop_uses_stq": 1,
        "s1_req_0_addr": 40,
        "_prober_io_meta_write_bits_idx": 6,
        "_prober_io_req_ready": 1,
    }
    body = f"""assign valid = {reg(dc, "s2_valid_REG")};
assign kind = {reg(dc, "s2_type")};
assign resp = {reg(dc, "s2_send_resp_REG")};
assign ack = {reg(dc, "s2_send_store_ack_REG")};
assign nak = {reg(dc, "s2_send_nack_REG")};
assign hit = {reg(dc, "s2_nack_hit_0")};"""
    b = cone(
        "secondHW",
        fields,
        {"valid": 1, "kind": 3, "resp": 1, "ack": 1, "nak": 1, "hit": 1},
        logic(dc, fields, body),
    )
    fields = {
        "s2_valid_REG": 1,
        "s2_type": 3,
        "s2_send_resp_REG": 1,
        "s2_send_store_ack_REG": 1,
        "s2_send_nack_REG": 1,
        "s2_nack_hit_0": 1,
        "s2_hit_0": 1,
        "s2_nack_victim_0": 1,
        "s2_nack_wb_0": 1,
        "_mshrs_io_req_0_ready": 1,
        "s2_sc_fail": 1,
        "io_lsu_exception": 1,
        "s2_req_0_uop_uses_ldq": 1,
        "s2_req_0_uop_mem_cmd": 5,
    }
    body = f"""assign resp = {equation(dc, "io_lsu_resp_0_valid")};
assign ack = {equation(dc, "io_lsu_store_ack_0_valid")};
assign store = {reg(dc, "s3_valid")};
assign primary = {equation(dc, "mshrs_io_req_0_valid")};"""
    # The default Q value vanishes when the register is always assigned.
    if a.count("i14") == 1:
        a = a.replace("(i14 :", "(_i14 :")
    return (
        a
        + b
        + cone(
            "accessHW",
            fields,
            {"resp": 1, "ack": 1, "store": 1, "primary": 1},
            logic(dc, fields, body),
        )
    )


def modules(out):
    sv = (out / "BoomTile.sv").read_text()
    logic = controller(module(sv, "BoomMSHR")) + routes(
        module(sv, "BoomMSHRFile"), module(sv, "BoomNonBlockingDCache")
    )
    logic += access(module(sv, "BoomNonBlockingDCache"))
    first, second = (FORMAL / "Hazard.lean.in").read_text().split("-- module Hazard\n")
    return {"HazardBits.lean": first.replace("@logic@", logic), "Hazard.lean": second}
