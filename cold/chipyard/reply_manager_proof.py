"""Project the manager source register and selected D outputs at one slot."""

from fabric_proof import (
    FORMAL,
    INPUTS,
    REGS,
    cone,
    declarations,
    equation,
    next_state,
    one,
    process,
    replace,
    wire,
)


def capture(sv):
    # Preserve every enclosing guard and nonblocking priority. The other
    # registers are already checked by slotHW against this same process.
    block = replace(
        process(sv, "contexts"),
        [
            ("|probes_q", "probes_pending"),
            ("|invalidates_q", "inv_pending"),
            ("|stalled_by_c[t]", "stalled"),
            ("c_ack && matching_probe && b_slot[src] == W'(t)", "probe_hit"),
            ("m == W'(t)", "mem_sel"),
            ("entry == W'(t)", "chosen_entry"),
            ("matching_response && r == W'(t)", "(resp_match && state_q == WAIT_MEM)"),
            ("d_fire[port]", "d_accept"),
            ("auto_buffer_out_c_bits_source[src]", "c_src"),
            ("auto_buffer_out_a_bits_source[src]", "a_src"),
        ],
    )
    inputs = {"source_q": 4, "a_src": 4, "c_src": 4}
    body = (
        declarations(sv)
        + wire(sv, "store")
        + wire(sv, "end_beat")
        + next_state(block, {"source_q": 4}, [*REGS, "hart_q"])
    )
    rtl = cone("managerHW", inputs | REGS | INPUTS, {"n_source_q": 4}, body)
    args = (
        " ".join("s." + k for k in REGS)
        + "\n    "
        + " ".join("p.atomic" if k == "at" else "p." + k for k in INPUTS)
    )
    return (
        rtl
        + f"""
def saveSource (old a c : BitVec 4) (s : Slot) (p : Pins) :=
  managerHW old a c {args}
"""
    )


def outputs(sv):
    for name in ("source", "response", "size", "acquire"):
        if equation(sv, name + "[t]") != name + "_q":
            raise ValueError("manager output link changed for " + name)
    if one(r", d = ([^,]+), inv = i_slot\[h\];", sv) != "d_slot[h]":
        raise ValueError("manager D slot changed")
    body = ""
    for field in ("source", "sink", "opcode", "size"):
        value = equation(sv, "auto_buffer_out_d_bits_" + field + "[h]")
        value = value.replace("[d]", "").replace("4'(d)", "idx")
        body += f"assign out_{field} = {value};\n"
    return cone(
        "selectedDHW",
        {"source": 4, "idx": 4, "response": 3, "size": 4, "acquire": 1},
        {"out_source": 4, "out_sink": 4, "out_opcode": 3, "out_size": 4},
        body,
    )


def certificate(out):
    sv = (out / "NativeFabric.sv").read_text()
    return (
        (FORMAL / "ReplyManager.lean.in")
        .read_text()
        .replace("@logic@", capture(sv) + outputs(sv))
    )
