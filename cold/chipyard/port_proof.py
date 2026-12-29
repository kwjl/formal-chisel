"""Translate the TL-C response and memory issue arbiters into Lean."""

import json
import re


def certificate(out):
    from fabric_proof import (
        FORMAL,
        bits,
        cone,
        declarations,
        equation,
        next_state,
        one,
        process,
        replace,
        wire,
    )

    sv = re.sub(r"//[^\n]*", "", (out / "NativeFabric.sv").read_text())
    depth = json.loads((out / "fabric.json").read_text())["transactions"]
    if depth not in (4, 8, 16):
        raise ValueError("unexpected manager scheduler depth")
    w = depth.bit_length() - 1
    constants = f"localparam integer DEPTH = {depth}, W = {w};\n"
    select = one(
        r"^  (function automatic \[W-1:0\] select_slot\(.*?^  endfunction)", sv
    )
    rotate = one(r"^  (function automatic \[W-1:0\] rotate\(.*?^  endfunction)", sv)
    functions = constants + select + "\n" + rotate + "\n"
    pick = cone(
        "rotateHW",
        {"mask": depth, "start": w},
        {"pick": w},
        functions + "assign pick = rotate(mask,start);",
    )
    entry = cone(
        "entryHW",
        {"collecting": depth, "free_slots": depth},
        {"chosen": w, "cont": 1},
        constants
        + select
        + "\n"
        + wire(sv, "continuation")
        + "\n"
        + wire(sv, "entry")
        + "\nassign chosen = entry; assign cont = continuation;",
    )

    # One watched request bit and one context. The D/E inputs here
    # are indexed by the context's owner. The B/I/D request bits use
    # the watched port, with "own" the hart comparison on D.
    states = one(r"^  (localparam \[3:0\] FREE=[^;]+;)", sv.split("endmodule", 1)[0])
    masks = constants + states + "\n"
    outputs = {}
    for net in (
        "free_slots[t]",
        "issuable[t]",
        "b_req[t]",
        "i_req[t]",
        "d_req[t]",
        "snooped[h]",
    ):
        key = net.split("[")[0]
        outputs[key] = 1
        masks += f"assign {key} = {equation(sv, net)};\n"
    for net in ("delivering", "selected", "ack"):
        masks += one(r"^      (wire " + net + r" = [^;]+;)", sv) + "\n"
        outputs[net + "_out"] = 1
        masks += f"assign {net}_out = {net};\n"
    masks = replace(
        masks,
        [
            ("state[t]", "phase"),
            ("probes[t][h]", "probe"),
            ("invalidates[t][h]", "inv"),
            ("hart[t] == H'(h)", "own"),
            ("i_fire[h]", "i_fire"),
            ("i_slot[h]", "i_slot"),
            ("d_slot[port]", "d_slot"),
            ("d_active[port]", "d_active"),
            ("e_fire[port]", "e_fire"),
            ("bad_ack[port]", "bad"),
            ("auto_buffer_out_e_bits_sink[port]", "sink"),
        ],
    )
    gates = cone(
        "gatesHW",
        {
            "phase": 4,
            **bits("probe inv own i_fire d_active e_fire bad"),
            "t": w,
            "i_slot": w,
            "d_slot": w,
            "sink": 4,
        },
        outputs,
        masks,
    )

    # One arbitrary hart. Vector wires are only projected through bitwise
    # operators. A matching C ack represents a taken reply from this hart.
    regs = {
        "b_slot_q": w,
        "i_slot_q": w,
        "d_slot_q": w,
        **bits("b_active_q b_sent_q i_active_q d_active_q"),
    }
    inputs = {
        **bits("reset b_ready i_ready d_ready take c_ack line_match cw"),
        "b_req": depth,
        "i_req": depth,
        "d_req": depth,
        "d_beat": 2,
        "d_last": 2,
    }
    body = functions
    aliases = one(r"^      (wire \[W-1:0\] b = .*?;)", sv)
    body += aliases + "\n"
    for code, stem in (
        ("b", "auto_buffer_out_b"),
        ("i", "inv"),
        ("d", "auto_buffer_out_d"),
    ):
        body += f"wire {stem}_valid = " + equation(sv, f"{stem}_valid[h]") + ";\n"
        body += wire(sv, code + "_fire").replace("[N-1:0] ", "") + "\n"
        body += one(r"^      (wire \[W-1:0\] next_" + code + r" = [^;]+;)", sv) + "\n"
        body += f"assign {code}_valid = {stem}_valid;\n"
    # With cw[h] asserted, src is this hart. Other harts cannot retire
    # this probe. Expose only the address comparison as a cut.
    match = wire(sv, "matching_probe")
    body += (
        replace(
            match,
            [
                ("b_active[src]", "b_active_q"),
                ("b_sent[src]", "b_sent_q"),
                ("b_fire[src]", "b_fire"),
                ("addr[31:6] == line[b_slot[src]]", "line_match"),
            ],
        )
        + "\n"
    )
    body += next_state(process(sv, "ports"), regs)
    links = []
    for name in (
        "b_slot",
        "i_slot",
        "d_slot",
        "b_active",
        "b_sent",
        "i_active",
        "d_active",
    ):
        links.append((name + "[h]", equation(sv, name + "[h]")))
    body = replace(
        body,
        links
        + [
            ("auto_buffer_out_b_ready", "b_ready"),
            ("inv_ready", "i_ready"),
            ("auto_buffer_out_d_ready", "d_ready"),
            ("cw[h]", "cw"),
            ("beat[d]", "d_beat"),
            ("last[d]", "d_last"),
            ("b_fire[h]", "b_fire"),
            ("i_fire[h]", "i_fire"),
            ("d_fire[h]", "d_fire"),
        ],
    )
    ports = cone(
        "portHW",
        regs | inputs,
        {"n_" + k: v for k, v in regs.items()} | bits("b_valid i_valid d_valid"),
        body,
    )

    # The winner side of the C response and the real I/D handshake
    # signals must be the same ones used by the port state machine.
    hit = one(r"^            if \(take && (c_ack && [^;\n]+)\)$", sv)
    cross = constants
    for code, stem in (
        ("b", "auto_buffer_out_b"),
        ("i", "inv"),
        ("d", "auto_buffer_out_d"),
    ):
        cross += f"wire {stem}_valid = " + equation(sv, f"{stem}_valid[h]") + ";\n"
        cross += wire(sv, code + "_fire").replace("[N-1:0] ", "") + "\n"
        cross = replace(cross, [(stem + "_ready", code + "_ready")])
    cross += match + "\nassign hit = " + hit + ";\n"
    cross += "assign snoop = i_fire; assign accept_d = d_fire;\n"
    cross = replace(
        cross,
        [(k, v) for k, v in links if k in cross]
        + [
            ("b_active[src]", "b_active_q"),
            ("b_sent[src]", "b_sent_q"),
            ("b_fire[src]", "b_fire"),
            ("b_slot[src]", "b_slot_q"),
            ("addr[31:6] == line[b_slot_q]", "line_match"),
        ],
    )
    handshakes = cone(
        "crossHW",
        {
            **bits(
                "b_active_q b_sent_q i_active_q d_active_q reset b_ready i_ready d_ready c_ack line_match"
            ),
            "b_slot_q": w,
            "t": w,
        },
        bits("hit snoop accept_d"),
        cross,
    )

    # Scalarize both lookups *after* the full tag equality. A response
    # evaluated at r=t reads this slot's state. The assignment to hart_q
    # is a single write under the fresh-accept path of the same process.
    context = process(sv, "contexts")
    allocate = one(
        r"^          if \((take && !clean_reply && [^\n]+)\) begin\n"
        r"            if \(continuation\) begin\n.*?"
        r"^            end else begin\n              hart_q <= src;",
        context,
    )
    if len(re.findall(r"\bhart_q\s*<=", context)) != 1:
        raise ValueError("unexpected hart_q writer")
    issue_sel = one(
        r"^          if \(valid && ready && ([^\n]+)\) state_q <= WAIT_MEM;", context
    )
    resp_sel = one(r"^          if \(resp_valid && ([^\n]+)\) begin$", context)
    collection = replace(
        wire(sv, "collecting"),
        [("[DEPTH-1:0] ", ""), ("c_collect[src]", "cc"), ("a_collect[src]", "ac")],
    )
    control = constants + states + "\n"
    control += "\n".join(
        wire(sv, k) for k in ("r", "matching_response", "c_ack", "clean_reply")
    )
    control += f"""
wire ac = {equation(sv, "a_collect[h][t]")};
wire cc = {equation(sv, "c_collect[h][t]")};
{collection}
assign continued = collecting;
assign clean = clean_reply;
assign reply = c_ack;
assign free_bit = {equation(sv, "free_slots[t]")};
assign choose = {allocate.split("&& ")[-1]};
assign capture = ({allocate}) && !continuation;
assign mem_sel = {issue_sel};
assign tag = {equation(sv, "tag")};
assign matched = {resp_sel};
"""
    control = replace(
        control,
        [
            ("state[r]", "phase"),
            ("state[t]", "phase"),
            ("eviction[t]", "evict"),
            ("hart[t] == H'(h)", "same_hart"),
        ],
    )
    decode = cone(
        "decodeHW",
        {
            "phase": 4,
            **bits("evict same_hart take is_c continuation"),
            "op": 3,
            "entry": w,
            "m": w,
            "t": w,
            "resp_tag": 4,
        },
        {
            **bits("continued clean reply free_bit choose capture mem_sel"),
            "tag": 4,
            "matched": 1,
        },
        control,
    )

    # The register enables for the directory are derived from the
    # selected input transaction, including invalid atomic detection.
    request = declarations(sv) + "\n".join(
        wire(sv, k) for k in ("new_request", "grant", "invalid_atomic", "invalid")
    )
    install = cone(
        "installHW",
        {
            **bits("take continuation clean_reply is_c corrupt"),
            "op": 3,
            "at": 6,
            "sz": 4,
            "addr": 32,
        },
        bits("fresh acquire bad_request"),
        request
        + "\nassign fresh = new_request; assign acquire = grant; assign bad_request = invalid;",
    )

    # The memory interlock shares a process with unrelated directory writes.
    # Only the selected cursor, held slot and busy bit are state for this cone.
    busy_reset = one(r"^      (mem_busy <= [^;]+;\n      cursor <= [^;]+;)", sv)
    issue = one(
        r"^      (if \(valid\) begin\n        chosen <= [^;]+;.*?^      end)$", sv
    )
    memregs = {"chosen": w, "cursor": w, "mem_busy": 1}
    block = f"if (reset) begin\n{busy_reset}\nend else begin\n{issue}\nend"
    body = (
        functions + wire(sv, "m") + "\nassign valid = " + equation(sv, "valid") + ";\n"
    )
    body += "assign slot = m;\n" + next_state(block, memregs)
    memory = cone(
        "memoryHW",
        memregs | bits("reset ready") | {"issuable": depth},
        {"n_" + k: v for k, v in memregs.items()} | {"slot": w, "valid": 1},
        body,
    )

    return (
        (FORMAL / "Ports.lean.in")
        .read_text()
        .replace(
            "@cones@",
            pick + entry + ports + memory + gates + handshakes + decode + install,
        )
        .replace("@depth@", str(depth))
        .replace("@ptr@", str(w))
    )
