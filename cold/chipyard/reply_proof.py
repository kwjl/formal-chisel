"""Extract the four BOOM GrantData destinations and GrantAck return path."""

from fabric_proof import FORMAL, cone, equation
from permission_proof import check, logic, module, pins
from replay_proof import writers


def capture(ms):
    inputs = {
        "state": 5,
        "grantack_valid": 1,
        "grantack_bits_sink": 4,
        "io_mem_grant_bits_sink": 4,
        "io_mem_grant_valid": 1,
        "io_mem_grant_bits_opcode": 3,
        "io_mem_grant_bits_size": 4,
        "r_counter": 8,
    }
    outputs = {"n_grantack_bits_sink": 4, "ready": 1, "valid": 1, "sink": 4, "last": 1}
    code = writers(ms, {"grantack_bits_sink": 4})
    for key, field in [
        ("ready", "grant_ready"),
        ("valid", "finish_valid"),
        ("sink", "finish_bits_sink"),
    ]:
        code += f"assign {key} = {equation(ms, 'io_mem_' + field)};\n"
    code += "assign last = refill_done;\n"
    return cone("ackHW", inputs, outputs, logic(ms, inputs, code))


def arbiter(mf, dc):
    fields = {"opcode": 3, "size": 4, "source": 3, "sink": 4, "data": 128, "param": 2}
    fp = pins(dc, "BoomMSHRFile", "mshrs")
    check(
        fp,
        {
            "clock": "clock",
            "reset": "reset",
            "io_mem_grant_ready": "_mshrs_io_mem_grant_ready",
            "io_mem_finish_ready": "auto_out_e_ready",
            "io_mem_finish_valid": "auto_out_e_valid",
            "io_mem_finish_bits_sink": "auto_out_e_bits_sink",
            **{"io_mem_grant_bits_" + k: "auto_out_d_bits_" + k for k in fields},
        },
    )
    inputs = {
        "reset": 1,
        "io_mem_grant_bits_source": 3,
        "fromD": 1,
        "io_mem_finish_ready": 1,
        "beatsLeft_1": 1,
    }
    inputs.update({f"state_1_{n}": 1 for n in range(4)})
    outputs = {"n_beatsLeft_1": 1, "toD": 1, "toE": 1, "sink": 4}
    code = writers(mf, {"beatsLeft_1": 1})
    for i in range(4):
        pp = pins(mf, "BoomMSHR", f"mshrs_{i}")
        wires = {
            "io_mem_" + k: f"_mshrs_{i}_io_mem_" + k
            for k in ("grant_ready", "finish_valid", "finish_bits_sink")
        }
        check(
            pp,
            {
                "clock": "clock",
                "reset": "reset",
                **wires,
                **{
                    "io_mem_grant_bits_" + k: "io_mem_grant_bits_" + k
                    for k in fields
                    if k != "source"
                },
            },
        )
        inputs.update({v: 4 if k.endswith("sink") else 1 for k, v in wires.items()})
        outputs[f"d{i}"] = outputs[f"e{i}"] = 1
        code += f"assign d{i} = {pp['io_mem_grant_valid']};\nassign e{i} = {pp['io_mem_finish_ready']};\n"
    code += f"""assign toD = {equation(mf, "io_mem_grant_ready")};
assign toE = {equation(mf, "io_mem_finish_valid")};
assign sink = {equation(mf, "io_mem_finish_bits_sink")};
"""
    code = logic(mf, inputs | {"io_mem_grant_valid": 1}, code)
    gate = f"""assign passed = {fp["io_mem_grant_valid"]};
assign ready = {equation(dc, "auto_out_d_ready")};"""
    gate_inputs = {
        "auto_out_d_bits_source": 3,
        "auto_out_d_valid": 1,
        "_mshrs_io_mem_grant_ready": 1,
    }
    return cone(
        "gateHW", gate_inputs, {"passed": 1, "ready": 1}, logic(dc, gate_inputs, gate)
    ) + cone("arbHW", inputs, outputs, code.replace("io_mem_grant_valid", "fromD"))


def certificate(out):
    sv = (out / "BoomTile.sv").read_text()
    control = capture(module(sv, "BoomMSHR"))
    mux = arbiter(module(sv, "BoomMSHRFile"), module(sv, "BoomNonBlockingDCache"))
    return (FORMAL / "ReplyBits.lean.in").read_text().replace("@logic@", control + mux)


def modules(out):
    return {
        "ReplyBits.lean": certificate(out),
        "ReplyA.lean": (FORMAL / "ReplyA.lean.in")
        .read_text()
        .replace("@logic@", acquire((out / "BoomTile.sv").read_text())),
    } | {
        name + ".lean": (FORMAL / (name + ".lean.in")).read_text()
        for name in ("ReplyRoute", "ReplyOrder", "Reply")
    }


def acquire(sv):
    ms = module(sv, "BoomMSHR")
    mf = module(sv, "BoomMSHRFile")
    dc = module(sv, "BoomNonBlockingDCache")
    p = pins(dc, "BoomMSHRFile", "mshrs")
    check(
        p,
        {
            "io_mem_acquire_ready": "auto_out_a_ready",
            "io_mem_acquire_valid": "_mshrs_io_mem_acquire_valid",
            "io_mem_acquire_bits_opcode": "_mshrs_io_mem_acquire_bits_opcode",
            "io_mem_acquire_bits_source": "auto_out_a_bits_source",
            "io_mem_acquire_bits_address": "auto_out_a_bits_address",
        },
    )
    check(
        {k: equation(dc, "auto_out_a_" + k) for k in ["valid", "bits_opcode"]},
        {k: "_mshrs_io_mem_acquire_" + k for k in ["valid", "bits_opcode"]},
    )
    inputs = {"io_id": 2, "req_addr": 40, "state": 5}
    fields = {"valid": 1, "bits_source": 3, "bits_address": 32}
    code = "".join(
        f"assign q{k} = {equation(ms, 'io_mem_acquire_' + k)};\n" for k in fields
    )
    issue = cone(
        "issueHW",
        inputs,
        {"q" + k: v for k, v in fields.items()},
        logic(ms, inputs, code),
    )
    fields["bits_opcode"] = 3
    inputs = {
        "io_mem_acquire_ready": 1,
        "beatsLeft": 8,
        **{f"state_{j}": 1 for j in range(5)},
    }
    inputs.update({"_mmios_0_io_mem_access_" + k: w for k, w in fields.items()})
    outputs = {"p" + k: w for k, w in fields.items()}
    code = "".join(
        f"assign p{k} = {equation(mf, 'io_mem_acquire_' + k)};\n" for k in fields
    )
    for j in range(4):
        pinsj = pins(mf, "BoomMSHR", f"mshrs_{j}")
        wires = {
            "io_mem_acquire_" + k: f"_mshrs_{j}_io_mem_acquire_" + k
            for k in fields
            if k != "bits_opcode"
        }
        check(pinsj, wires | {"io_id": f"2'h{j}"})
        inputs.update(
            {v: fields[k.removeprefix("io_mem_acquire_")] for k, v in wires.items()}
        )
        outputs[f"r{j}"] = 1
        code += f"assign r{j} = {pinsj['io_mem_acquire_ready']};\n"
    return (
        hold(sv, mf) + issue + cone("muxHW", inputs, outputs, logic(mf, inputs, code))
    )


def hold(sv, mf):
    mm = module(sv, "BoomIOMSHR")
    check(
        pins(mf, "BoomIOMSHR", "mmios_0"),
        {
            "io_mem_access_bits_" + k: "_mmios_0_io_mem_access_bits_" + k
            for k in ["size", "opcode", "address", "source"]
        },
    )
    body = writers(mf, {"beatsLeft": 8})
    inputs = {
        "reset": 1,
        "beatsLeft": 8,
        "winner_4": 1,
        "io_mem_acquire_ready": 1,
        "io_mem_acquire_valid_0": 1,
        "req_uop_mem_cmd": 5,
        "req_uop_mem_size": 2,
    }
    io = "".join(
        f"wire [{w - 1}:0] _mmios_0_io_mem_access_bits_{k} = {equation(mm, 'io_mem_access_bits_' + k)};\n"
        for k, w in [("opcode", 3), ("size", 4)]
    )
    io += "assign op = _mmios_0_io_mem_access_bits_opcode;\n"
    data = logic(mm, inputs, io)
    body = logic(
        mf,
        inputs
        | {
            "_mmios_0_io_mem_access_bits_opcode": 3,
            "_mmios_0_io_mem_access_bits_size": 4,
        },
        body,
    )
    return cone("holdHW", inputs, {"n_beatsLeft": 8, "op": 3}, data + body)
