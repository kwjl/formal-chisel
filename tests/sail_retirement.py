"""Translate declared retirement and physical write pins using native CIRCT."""

import json
from pathlib import Path

SAIL = Path(__file__).resolve().parents[1] / "cold/sail"


def ports(view):
    # The generated ROB has one flop per row for each status bit.
    inputs = view["inputs"].copy()
    for key, count in view.get("vectors", {}).items():
        for j in range(count):
            inputs[f"{key}_{j}"] = 1
    return inputs


def packed(name, view):
    """Accept a packed bit vector per bank while keeping each RTL input explicit."""
    widths = [*view["inputs"].values(), *view["vectors"].values()]
    args = " ".join(f"(a{i} : BitVec {width})" for i, width in enumerate(widths))
    n = len(view["inputs"])
    pins = [f"a{i}" for i in range(n)]
    for i, count in enumerate(widths[n:], n):
        pins += [f"(a{i}.extractLsb' {j} 1)" for j in range(count)]
    return f"def {name}Packed {args} :=\n  {name} " + " ".join(pins)


def inject_faults(rtl, name):
    # One independent fault per cut. Keep them in memory and translate
    # the two modified tiles exactly as we translate the original files.
    faults = {
        "retireRocket": [
            (".W0_addr (~_GEN_46)", ".W0_addr (_GEN_46)"),
            ("mem_reg_wdata <= _alu_io_out;", "mem_reg_wdata <= ~_alu_io_out;"),
            ("wb_reg_inst <= mem_reg_inst;", "wb_reg_inst <= ~mem_reg_inst;"),
        ],
        "boomWrite": [
            (
                ".io_write_ports_3_bits_data (_alu_exe_unit_1_io_alu_resp_bits_data)",
                ".io_write_ports_3_bits_data (~_alu_exe_unit_1_io_alu_resp_bits_data)",
            ),
            (
                "will_commit_2 & ~_GEN_1943[rob_head]",
                "will_commit_2 & _GEN_1943[rob_head]",
            ),
            (
                "io_commit_uops_0_ldst = _rob_compact_uop_bypassed_WIRE[19:14]",
                "io_commit_uops_0_ldst = _rob_compact_uop_bypassed_WIRE[18:13]",
            ),
        ],
    }
    for before, after in faults[name]:
        if rtl.count(before) != 1:
            raise AssertionError(f"unexpected retirement fault site {before!r}")
        rtl = rtl.replace(before, after)
    return rtl


def lane_views():
    """Check each instantiated execution path against its declared unit."""
    spec = json.loads((SAIL / "IntegerViews.json").read_text())["boomResponse"]
    inputs = spec["inputs"] | {
        "exe_uop_valid": 1,
        "exe_uop_bits_fu_code_0": 1,
        "exe_uop_bits_pdst": 7,
        "exe_uop_bits_dst_rtype": 2,
    }
    outputs = {
        "io_alu_resp_valid": 1,
        "io_alu_resp_bits_uop_pdst": 7,
        "io_alu_resp_bits_uop_dst_rtype": 2,
        **spec["outputs"],
    }
    for i, unit in enumerate(("ALUExeUnit", "ALUExeUnit_1", "ALUExeUnit_2")):
        name = f"boomLane{i}"
        path = f"alu_exe_unit_{i}."
        yield (
            name,
            {path + k: v for k, v in inputs.items()},
            {path + k: v for k, v in outputs.items()},
            "BoomCore",
        )
        # The native translator rejects unequal slices with the same name.
        yield (name, inputs, outputs, unit)


def retirement_views(product, out, *, faults=False):
    from comb_proof import extract

    views = json.loads((SAIL / "RetireViews.json").read_text())
    namespace = "RetireFaults" if faults else "RetireViews"
    lines = [
        "import RetireViews" if faults else "import Std.Tactic.BVDecide",
        f"namespace {namespace}",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 3000000",
    ]
    for name, extra in [
        ("retireRocket", ["executeRocket", "validRocket"]),
        ("boomWrite", ["boomSlots", "boomDest"]),
    ]:
        view = views[name]
        rtl = (product / view["file"]).read_text()
        more = [
            (k, ports(views[k]), views[k]["outputs"], views[k]["top"]) for k in extra
        ]
        if faults:
            rtl = inject_faults(rtl, name)
        elif name == "boomWrite":
            more.extend(lane_views())
        lines.append(
            extract(
                rtl,
                view["top"],
                ports(view),
                view["outputs"],
                name,
                slice=True,
                views=more,
            )
        )
    lines.append(packed("boomSlots", views["boomSlots"]))
    if faults:
        lines.append((SAIL / "RetireFaults.lean.in").read_text())
    lines.append(f"end {namespace}")
    out.write_text("\n".join(lines) + "\n")
