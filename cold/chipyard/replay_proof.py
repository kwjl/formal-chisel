"""Extract replay authorization and the two-stage BOOM replay queue."""

import re

from fabric_proof import FORMAL, equation, next_state, one
from permission_proof import check, logic, module, pins
from probe_proof import emit


def writers(sv, regs):
    blocks = re.findall(
        r"always @\(posedge clock\) (begin\n.*?^  end)", sv, re.MULTILINE | re.DOTALL
    )
    out = []
    for k in regs:
        pat = r"\b" + k + r"\s*<="
        (block,) = [b for b in blocks if re.search(pat, b)]
        if len(re.findall(pat, block)) != len(re.findall(pat, sv)):
            raise ValueError("multiple writers for " + k)
        out.append(block)
    return next_state("\n".join(out), regs)


def mshr(ms):
    regs = {
        "state": 5,
        "req_uop_mem_cmd": 5,
        "new_coh_state": 2,
        "finish_to_prefetch": 1,
    }
    inputs = {
        "reset": 1,
        "io_prober_state_valid": 1,
        "io_prober_state_bits": 40,
        "req_addr": 40,
        "io_req_addr": 40,
        "io_req_uop_mem_cmd": 5,
        "io_req_tag_match": 1,
        "io_req_old_meta_coh_state": 2,
        "io_req_pri_val": 1,
        "io_req_sec_val": 1,
        "io_req_is_probe": 1,
        "io_clear_prefetch": 1,
        "io_mem_grant_valid": 1,
        "io_mem_grant_bits_opcode": 3,
        "io_mem_grant_bits_size": 4,
        "io_mem_grant_bits_param": 2,
        "r_counter": 8,
        "io_mem_acquire_ready": 1,
        "_rpq_io_enq_ready": 1,
        "_rpq_io_deq_bits_uop_mem_cmd": 5,
        "_rpq_io_deq_valid": 1,
        "_rpq_io_empty": 1,
        "io_replay_ready": 1,
        "io_resp_ready": 1,
        "grant_had_data": 1,
        "commit_line": 1,
        "io_meta_read_ready": 1,
        "io_meta_resp_valid": 1,
        "io_meta_resp_bits_coh_state": 2,
        "io_meta_write_ready": 1,
        "io_wb_req_ready": 1,
        "io_wb_resp": 1,
        "io_refill_ready": 1,
        "refill_ctr": 2,
        "io_mem_finish_ready": 1,
        "grantack_valid": 1,
    }
    outputs = {"enq": 1, "deq": 1, "done": 1, "secondary": 1, "hit": 1, "store": 1}
    outputs.update(n_req_addr=40, finish=1)
    body = (
        writers(ms, regs)
        + "\n"
        + writers(ms, {"req_addr": 40})
        + """
assign enq=rpq_io_enq_valid;
assign deq=rpq_io_deq_ready;
assign done=refill_done;
assign finish=io_mem_finish_valid;
assign secondary=io_req_sec_rdy_0;
assign hit=is_hit;
assign store=_GEN_31;
"""
    )
    return emit("M", regs, inputs, outputs, logic(ms, inputs | regs, body))


def queue(q, skid):
    # Verify all 15 concrete write decoders and reduce their identical
    # transition to an arbitrary watched index. The pointers never hit 15.
    for n in range(15):
        for guard, expr in [
            (2 * n, f"enq_ptr_value == 4'h{n:X}"),
            (2 * n + 1, f"do_enq & _GEN_{2 * n}"),
        ]:
            actual = one(r"wire\s+_GEN_" + str(guard) + r"\s*=\s*([^;]+);", q)
            if actual != expr:
                raise ValueError("unexpected replay write decoder")
        field = f"uops_{n}_mem_cmd"
        actual = writers(q, {field: 5})
        expected = (
            f"always_comb begin\nn_{field} = {field};\nbegin\n"
            f"    if (_GEN_{2 * n + 1})\n      n_{field} = io_enq_bits_uop_mem_cmd;\n  end\nend\n"
        )
        if actual != expected:
            raise ValueError("unexpected replay write")
    table = one(r"wire\s+\[15:0\]\[4:0\]\s+_GEN_112\s*=\s*\{([^;]+)\};", q)
    if (
        re.sub(r"\s+", "", table)
        != ",".join("{uops_" + str(k) + "_mem_cmd}" for k in (0, *range(14, -1, -1)))
        or equation(q, "io_deq_bits_uop_mem_cmd") != "_GEN_112[deq_ptr_value]"
    ):
        raise ValueError("unexpected replay command mux")
    regs = {"enq_ptr_value": 4, "deq_ptr_value": 4, "maybe_full": 1, "watched": 5}
    inputs = {
        "reset": 1,
        "io_enq_valid": 1,
        "io_enq_bits_uop_mem_cmd": 5,
        "io_deq_ready": 1,
        "io_brupdate_b1_mispredict_mask": 16,
        "io_enq_bits_uop_br_mask": 16,
        "io_flush": 1,
        "io_enq_bits_uop_uses_ldq": 1,
        "head_valid": 1,
        "k": 4,
    }
    body = (
        writers(q, {k: w for k, w in regs.items() if k != "watched"})
        + """
assign ready=io_enq_ready;
assign valid=io_deq_valid;
assign empty=io_empty;
assign n_watched=do_enq & enq_ptr_value==k ? io_enq_bits_uop_mem_cmd : watched;
"""
    )
    # Cut before validity filtering. Any subset of live commands can be
    # killed, but an empty queue cannot produce a valid dequeue.
    body = logic(q.replace("_GEN[deq_ptr_value]", "head_valid"), regs | inputs, body)
    source = emit("Q", regs, inputs, {"ready": 1, "valid": 1, "empty": 1}, body)
    regs = {"out_valid": 1, "out_uop_mem_cmd": 5}
    inputs = {
        "reset": 1,
        "io_deq_ready": 1,
        "_main_io_deq_valid": 1,
        "_main_io_empty": 1,
        "_main_io_deq_bits_uop_mem_cmd": 5,
        "io_brupdate_b1_mispredict_mask": 16,
        "_main_io_deq_bits_uop_br_mask": 16,
        "out_uop_br_mask": 16,
        "io_flush": 1,
        "_main_io_deq_bits_uop_uses_ldq": 1,
        "out_uop_uses_ldq": 1,
    }
    body = (
        writers(skid, regs)
        + """
assign pull=main_io_deq_ready;
assign valid=io_deq_valid;
assign empty=io_empty;
assign cmd=io_deq_bits_uop_mem_cmd;
"""
    )
    skid = skid.replace(
        "assign io_deq_bits_uop_mem_cmd =", "wire [4:0] io_deq_bits_uop_mem_cmd ="
    )
    return source + emit(
        "S",
        regs,
        inputs,
        {"pull": 1, "valid": 1, "empty": 1, "cmd": 5},
        logic(skid, regs | inputs, body),
    )


def certificate(out):
    sv = (out / "BoomTile.sv").read_text()
    dc = module(sv, "BoomNonBlockingDCache")
    mf = module(sv, "BoomMSHRFile")
    dc_d = pins(dc, "BoomMSHRFile", "mshrs")
    check(
        dc_d,
        {
            "io_mem_grant_valid": "~_wb_io_mem_grant_T_1 & auto_out_d_valid",
            "io_mem_grant_bits_source": "auto_out_d_bits_source",
            "io_mem_grant_bits_opcode": "auto_out_d_bits_opcode",
            "io_mem_grant_bits_param": "auto_out_d_bits_param",
            "io_mem_grant_bits_size": "auto_out_d_bits_size",
        },
    )
    if (
        one(r"wire\s+_wb_io_mem_grant_T_1\s*=\s*([^;]+);", dc)
        != "auto_out_d_bits_source == 3'h4"
    ):
        raise ValueError("misrouted writeback acknowledgement")
    for n, idx in enumerate((0, 2, 4, 7)):
        check(
            pins(mf, "BoomMSHR", f"mshrs_{n}"),
            {
                "io_mem_grant_valid": f"_GEN_{idx} & io_mem_grant_valid",
                "io_mem_grant_bits_opcode": "io_mem_grant_bits_opcode",
                "io_mem_grant_bits_param": "io_mem_grant_bits_param",
                "io_mem_grant_bits_size": "io_mem_grant_bits_size",
                "io_id": f"2'h{n}",
            },
        )
        if (
            one(r"wire\s+_GEN_" + str(idx) + r"\s*=\s*([^;]+);", mf)
            != f"io_mem_grant_bits_source == 3'h{n}"
        ):
            raise ValueError("misrouted replay grant")
    ms = module(sv, "BoomMSHR")
    q = module(sv, "BranchKillableQueue")
    skid = module(sv, "BranchKillableQueue_1")
    for parent, typ, inst, prefix in [
        (ms, "BranchKillableQueue_1", "rpq", "rpq"),
        (skid, "BranchKillableQueue", "main", "main"),
    ]:
        top = inst == "rpq"
        check(
            pins(parent, typ, inst),
            {
                "clock": "clock",
                "reset": "reset",
                "io_enq_valid": "rpq_io_enq_valid" if top else "io_enq_valid",
                "io_enq_ready": "_rpq_io_enq_ready" if top else "io_enq_ready",
                "io_enq_bits_uop_mem_cmd": "io_req_uop_mem_cmd"
                if top
                else "io_enq_bits_uop_mem_cmd",
                "io_deq_bits_uop_mem_cmd": f"_{prefix}_io_deq_bits_uop_mem_cmd",
                "io_deq_ready": f"{prefix}_io_deq_ready",
                "io_deq_valid": f"_{prefix}_io_deq_valid",
                "io_empty": f"_{prefix}_io_empty",
            },
        )
    defs = mshr(ms) + queue(q, skid)
    return (FORMAL / "Replay.lean.in").read_text().replace("@logic@", defs)
