"""Deterministic reset for the shared logic of the Large BOOM product.

The ordinary fabric is still used for the protocol proofs. The emitted
controller is checked against this transformation before publication, then
imported independently, including all reset muxes, in the SoC proof.
"""

import re


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"unexpected deterministic SoC source at {old!r}")
    return text.replace(old, new)


def zeros(fields, indent):
    return "\n".join(" " * indent + name + " <= '0;" for name in fields.split())


def fabric(src):
    src = once(
        src,
        "output reg fabric_fault\n);",
        "output wire fabric_fault\n);\n  reg fault_q;\n  assign fabric_fault = !reset && fault_q;",
    )
    src = src.replace("fabric_fault <=", "fault_q <=")
    src = once(src, "fault_q <= 0;", "fault_q <= 0;\n      result <= '{default:'0};")
    src = once(src, "if (!reset && capture)", "if (reset) source_q <= 0;\n    else if (capture)")
    src = once(
        src,
        "known <= 0;",
        """known <= 0;
      directory <= '{default:'0};
      owner <= '{default:'0};""",
    )
    src = once(
        src,
        "if (reset) reservations_q <= 0;",
        """if (reset) begin
      reservations_q <= 0;
      reserved_addr_q <= 0;
      reserved_size_q <= 0;
    end""",
    )
    src = once(src, "cursor <= 0;", "cursor <= 0;\n      chosen <= 0;")
    # Each generated context has a single writer per register, including
    # the four small payload and byte mask entries.
    src = once(
        src,
        """        always @(posedge clock) begin
          payload_q[u] <= payload_n[u];
          mask_q[u] <= mask_n[u];
        end""",
        "",
    )
    start = "        if (start) hart_q <= src;"
    end = "        invalidates_q <= invalidates_n;"
    a = src.index(start)
    b = src.index(end, a) + len(end)
    fields = "hart_q " + " ".join(re.findall(r"^        (\w+_q) <=", src[a:b], re.M))
    block = """        if (reset) begin
%s
          payload_q <= '{default:'0};
          mask_q <= '{default:'0};
        end else begin
          payload_q <= payload_n;
          mask_q <= mask_n;
%s
        end""" % (zeros(fields, 10), "\n".join("  " + s for s in src[a:b].splitlines()))
    return src[:a] + block + src[b:]


def memory(src):
    src = once(src, "output reg fault,", "output wire fault,")
    src = once(
        src,
        "  reg second;",
        """  reg second;
  reg fault_q;
  assign fault = !reset && fault_q;""",
    )
    src = src.replace("fault <=", "fault_q <=")
    fields = "writing addr_sent data_sent upper failed"
    arrays = "tag sector mask payload low_data high_data reads writes"
    clear = "\n".join("      " + f + " <= '{default:'0};" for f in arrays.split())
    src = once(src, "fault_q <= 0;", "fault_q <= 0;\n" + zeros(fields, 6) + "\n" + clear)
    for name in (
        "ar_bits_addr",
        "ar_bits_id",
        "aw_bits_addr",
        "aw_bits_id",
        "w_bits_data",
        "w_bits_strb",
        "w_bits_last",
    ):
        key = f"assign io_{name} = "
        expr = src.split(key)[1].split(";")[0]
        src = once(src, key + expr, key + f"reset ? '0 : ({expr})")
    return src


def responses(src):
    return once(
        src,
        "if (reset) local_valid <= 0;",
        """if (reset) begin
      local_valid <= 0;
      local_error <= 0;
      local_tag <= 0;
      local_data <= 0;
      reading <= 0;
      sector <= '{default:'0};
    end""",
    )


def devices(src):
    # Single driver for each timer or interrupt register. Preserve the
    # original CLINT/PLIC index arithmetic and the distinct reset values.
    for label, start, end, regs in [
        (
            "hart",
            "      always @(posedge clock)",
            "    end\n    for (c=",
            [("software_irq", "irq_q", ""), ("compare_time", "compare_q", "[63:0] ")],
        ),
        (
            "context_registers",
            "      always @(posedge clock)",
            "    end\n  endgenerate",
            [("enabled", "enable_q", ""), ("threshold", "threshold_q", "[2:0] ")],
        ),
    ]:
        a = src.index(start, src.index("begin : " + label))
        b = src.index(end, a)
        body = src[a:b]
        prefix = ""
        for dst, reg, width in regs:
            idx = "h" if label == "hart" else "c"
            pin = f"{dst}[{idx}]"
            prefix += f"      reg {width}{reg};\n      assign {pin} = {reg};\n"
            body = body.replace(pin, reg)
        src = src[:a] + prefix + body + src[b:]
    return src


RENDER = {
    "NativeMemory.sv": memory,
    "NativeFabric.sv": fabric,
    "NativeResponses.sv": responses,
    "NativeDevices.sv": devices,
}


def platform_leaf(src):
    """Use the very same one-write SRAM grammar as the private arrays."""
    from boom_reset import transform
    from boom_sram import parse

    match = re.search(r"^module (lines_\d+x\d+)\(\n", src, re.M)
    if not match or src.count("endmodule") != 2:
        raise ValueError("unexpected shared cache hierarchy")
    name = match[1]
    end = src.index("endmodule\n\n") + len("endmodule\n\n")
    logical = transform(src[:end], name, {name})
    physical = parse(logical).lower()
    tail = src[end:]
    inst = f"  {name} lines_ext (\n"
    return logical, physical, once(tail, inst, inst + "    .fcClear (reset),\n")


def platform(src):
    _, physical, rest = platform_leaf(src)
    return physical + rest


RENDER["NativePlatform.sv"] = platform


def render(files):
    return {
        name: RENDER[name](data.decode()).encode() if name in RENDER else data
        for name, data in files.items()
    }


def install(folder, fabric_inputs, cache_inputs):
    for files in (fabric_inputs, cache_inputs):
        for name, data in render(files).items():
            if name in RENDER:
                path = folder / name
                if path.read_bytes() != files[name]:
                    raise ValueError("shared controller changed before deterministic reset")
                path.write_bytes(data)
