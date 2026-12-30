"""Bind Rocket's redirect priority, actual tile link and frontend PC register."""

from pathlib import Path


def connected_views(product, out):
    from comb_proof import extract

    rtl = (product / "RocketTile.sv").read_text()
    probe = Path(__file__).resolve().parents[1] / "cold/sail/ConnectedProbe.sv"
    sv = rtl + "\n" + probe.read_text()
    control = {
        "core.io_dmem_s2_nack": 1, "core.wb_reg_replay": 1,
        "core.wb_reg_valid": 1, "core.wb_ctrl_rocc": 1, "core.wb_reg_xcpt": 1,
        "core.wb_ctrl_mem": 1,
        **{"core.io_dmem_s2_xcpt_" + name: 1
           for name in ("pf_st", "pf_ld", "ae_st", "ae_ld", "ma_st", "ma_ld")},
        "redirect": 1, "target": 39,
        "core.wb_reg_pc": 40, "core.wb_reg_flush_pipe": 1,
        "core.csr.io_eret": 1, "core.csr.io_evec": 40,
    }
    request = {"core.io_imem_req_valid": 1, "core.io_imem_req_bits_pc": 40}
    receiver = {"frontend.io_cpu_req_valid": 1, "frontend.io_cpu_req_bits_pc": 40}
    side = {"replay": 1, "frontend.s2_pc": 40, "prediction": 39, "frontend.s1_pc": 40}
    code = extract(sv, "ConnectedProbe", control, request, "request", slice=True)
    code += extract(rtl, "RocketTile", request, receiver, "link", slice=True)
    code += extract(sv, "ConnectedFront", receiver | side,
                    {"frontend.s1_pc.next": 40}, "capture", slice=True)
    pin = ".io_cpu_req_bits_pc             (_core_io_imem_req_bits_pc)"
    if rtl.count(pin) != 1:
        raise ValueError("missing unique RocketTile redirect PC connection")
    broken = rtl.replace(pin, pin[:-1] + " ^ 40'h4)")
    code += extract(broken, "RocketTile", request, receiver, "broken", slice=True)
    out.write_text("import Std.Tactic.BVDecide\nnamespace ConnectedViews\n"
                   + code + "end ConnectedViews\n")
