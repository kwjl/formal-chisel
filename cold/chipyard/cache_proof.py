"""Project the emitted NativePlatform cache at an arbitrary watched row.

Check the entire memory wrapper and identify its clocked writers. Lookup
reads the selected old SRAM row and valid bit. The packed valid register
has one replication/one-hot update per bit. Specialize that bitwise update
to an arbitrary index before CIRCT lowering, preserving the actual controls
and address expressions. Unknown memory interfaces and updates are errors.
"""

import json
import re
from pathlib import Path

from fabric_proof import FORMAL, cone


def normalize(sv):
    return " ".join(re.sub(r"//[^\n]*", "", sv).split())


def memory(rows, w, bits):
    return normalize(f"""
    module lines_{rows}x{bits}(
      input [{w - 1}:0] R0_addr, input R0_en, input R0_clk,
      output [{bits - 1}:0] R0_data, input [{w - 1}:0] W0_addr,
      input W0_en, input W0_clk, input [{bits - 1}:0] W0_data );
    var logic [{bits - 1}:0] Memory[0:{rows - 1}];
    always @(posedge W0_clk) begin
      if (W0_en) Memory[W0_addr] <= W0_data;
    end
    assign R0_data = R0_en ? Memory[R0_addr] : {bits}'bx;
    endmodule
    module NativePlatform(
      input clock, input reset, input io_valid, input [31:0] io_address,
      input [15:0] io_wmask, output io_ready, output [127:0] io_rdata, output io_error,
      output io_mem_valid, input io_mem_ready, input io_mem_error, input [127:0] io_mem_rdata,
      input io_refill_valid, input [31:0] io_refill_address,
      output io_device_valid, input [127:0] io_device_rdata, input io_device_error );
    wire [{bits - 1}:0] _lines_ext_R0_data;
    """)


def project(code, rows, w, bits):
    def consume(pattern):
        nonlocal code
        found = re.match(pattern + " ", code)
        if not found:
            raise ValueError(f"unsupported cache structure at {code[:72]}")
        code = code[found.end() :]
        return found.groups()

    def expect(fragment):
        consume(re.escape(normalize(fragment)))

    def scalar(name):
        (rhs,) = consume(r"wire " + name + " = ([^;]+);")
        return f"wire {name} = {rhs};"

    # Check the asynchronous read and synchronous write implementation.
    expect(memory(rows, w, bits))
    # ROM data is an arbitrary 128-bit input. Keep the actual selection
    # predicate and mux, including the ROM and device arms, in the proof.
    consume(
        r"wire \[\d+:0\]\[127:0\] _GEN = '\{128'h[\da-fA-F]+(?:, 128'h[\da-fA-F]+)*\};"
    )
    body = [scalar(f"_GEN_{j}") for j in range(4)]
    expect(f"var logic [{rows - 1}:0] present;")
    lookup = f"io_address[{w + 3}:4]"
    expect(f"wire [{rows - 1}:0] _GEN_4 = {{{rows - w}'h0, {lookup}}};")
    expect(f"wire [{rows - 1}:0] _GEN_5 = present >> _GEN_4;")
    hit = scalar("_GEN_6")
    if hit.count("_GEN_5[0]") != 1:
        raise ValueError("unexpected cache lookup bit")
    body.append(hit.replace("_GEN_5[0]", "lookup_valid"))
    body.extend(scalar(k) for k in ("io_mem_valid_0", "_GEN_7", "_GEN_8"))

    # One column of (replicate(fill) & (1 << row)) |
    # (replicate(keep) | ~(1 << lookup)) & present. Only bitwise
    # operators are accepted between the recognized vector terms.
    expect(
        f"always @(posedge clock) begin if (reset) present <= {rows}'h0; else present <="
    )
    fill, a, idx, b, keep, c, d = consume(
        rf"\{{{rows}\{{([^{{}};]+)\}}\}} ([&|^]) {rows}'h1 << (io_\w+\[\d+:\d+\]) ([&|^]) "
        rf"\(\{{{rows}\{{([^{{}};]+)\}}\}} ([&|^]) ~\({rows}'h1 << _GEN_4\)\) ([&|^]) present;"
    )
    # Replication requires a one-bit operand. Accept only these scalar nets.
    for expr in (fill, keep):
        if not re.fullmatch(r"(?:_GEN_[0-3]|_GEN_[6-8]|[~() &|^])+", expr):
            raise ValueError("unsupported vector replication")
    body.append(
        f"assign next_valid = reset ? 1'b0 : ({fill}) {a} (watched == {idx}) {b} "
        f"(({keep}) {c} ~(watched == {lookup})) {d} watched_valid;"
    )
    expect(
        f"end lines_{rows}x{bits} lines_ext ( .R0_addr ({lookup}), .R0_en (1'h1), "
        ".R0_clk (clock), .R0_data (_lines_ext_R0_data),"
    )
    wa, we, wd = consume(
        r"\.W0_addr \(([^;]+?)\), \.W0_en \(([^;]+?)\), "
        r"\.W0_clk \(clock\), \.W0_data \(([^;]+?)\) \);"
    )
    body.extend(
        (
            f"assign write_index = {wa};",
            f"assign write_enable = {we};",
            f"assign write_line = {wd};",
        )
    )
    for k in ("io_ready", "io_rdata", "io_error", "io_mem_valid", "io_device_valid"):
        (rhs,) = consume(r"assign " + k + " = ([^;]+);")
        if k == "io_rdata":
            rhs = re.sub(r"_GEN\[io_address\[\d+:4\]\]", "boot_data", rhs)
        body.append(f"assign {k} = {rhs};")
    if code != "endmodule":
        raise ValueError("unexpected NativePlatform writer or module")

    inputs = {
        "reset": 1,
        "io_valid": 1,
        "io_address": 32,
        "io_wmask": 16,
        "io_mem_ready": 1,
        "io_mem_error": 1,
        "io_mem_rdata": 128,
        "io_refill_valid": 1,
        "io_refill_address": 32,
        "io_device_rdata": 128,
        "io_device_error": 1,
        "boot_data": 128,
        "lookup_valid": 1,
        "_lines_ext_R0_data": bits,
        "watched": w,
        "watched_valid": 1,
    }
    outputs = {
        "io_ready": 1,
        "io_rdata": 128,
        "io_error": 1,
        "io_mem_valid": 1,
        "write_index": w,
        "write_enable": 1,
        "write_line": bits,
        "next_valid": 1,
        "io_device_valid": 1,
    }
    return cone("cacheHW", inputs, outputs, "\n".join(body))


def certificate(out: Path) -> str:
    code = normalize((out / "NativePlatform.sv").read_text())
    header = re.match(r"module lines_(\d+)x(\d+)\(", code)
    if not header:
        raise ValueError("missing cache SRAM")
    rows, bits = map(int, header.groups())
    w = rows.bit_length() - 1
    if not 4 <= w <= 12 or rows != 1 << w or bits != 156 - w:
        raise ValueError("invalid cache geometry")
    ram = json.loads((out / "fabric.json").read_text())["regions"][0]
    base, mask = ram["base"], ram["mask"]
    if not (
        type(base) is int
        and type(mask) is int
        and 0 <= base <= 0xFFFFFFFF
        and 0 < mask < 0xFFFFFFFF
        and not (base & mask or mask & (mask + 1))
    ):
        raise ValueError("invalid RAM geometry")
    return (
        (FORMAL / "Cache.lean.in")
        .read_text()
        .replace("@width@", str(w))
        .replace("@tag@", str(28 - w))
        .replace("@bits@", str(bits))
        .replace("@mask@", str(mask))
        .replace("@base@", str(base))
        .replace("@logic@", project(code, rows, w, bits))
    )
