"""Spinal RegFileMem specialization for the asynchronous VexiiRiscv plugins.

Derived from VexiiRiscv regfile/RegFileMem.scala and compat/MultiportRam.scala
(Copyright 2023 SpinalHDL, MIT, see LICENSE.vexii). Elaborate the two zipped
port conversions, direct-memory case, and banked last-writer construction.
"""

import re
from functools import reduce


def lower_ports(scala, writes, reads):
    """Bind loop variables over the two zipped collections of Spinal records."""
    result = {}
    loops = re.findall(r"for\s*\(\((\w+), (\w+)\) <- \(conv\.(\w+), io\.(\w+)\)\.zipped\)\s*\{([^}]+)\}", scala)
    if len(loops) != 2:
        raise ValueError("Expected two RegFileMem conversions")
    for to, src, internal, external, body in loops:
        for i in range({"writes": writes, "reads": reads}[external]):
            env = {to: f"{internal}_{i}", src: f"io_{external}_{i}"}

            def expr(s):
                obj, *fields = s.split(".")
                return "_".join([env[obj], *fields])

            for line in body.strip().splitlines():
                dst, value = line.strip().split(" := ")
                result[expr(dst)] = expr(value)
    return result


def register_file(name, width, depth, writes, reads, ports, dual, combine):
    """Generate one physical RAM per write port when using the FPGA mux."""
    address = (depth - 1).bit_length()
    if not writes or not reads or address < 1:
        raise ValueError("Invalid Vexii register file geometry")
    body = [f"class {name} as {name} {{"]
    for i in range(writes):
        for label, bits in [("valid", 1), ("address", address), ("data", width), ("uopId", 16)]:
            body.append(f"input io_writes_{i}_{label}: U{bits}")
    for i in range(reads):
        body.extend([f"input io_reads_{i}_valid: U1", f"input io_reads_{i}_address: U{address}",
                     f"output io_reads_{i}_data: U{width}"])
    body.extend(["input clk: Clock", "input reset: U1"])
    banks = writes if dual else 1
    location_bits = (banks - 1).bit_length()
    for i in range(banks):
        body.append(f"val data{i} = Mem({depth}, U{width})")
        if banks > 1:
            body.append(f"val tag{i} = Mem({depth}, U{location_bits})")

    def read(bank, address, name):
        body.append(f"val {name} = memPort({bank}, read, {address}, clk)")
        return name

    def write(bank, address, value, name):
        body.extend([f"  val {name} = memPort({bank}, write, {address}, clk)", f"  {name} := {value}"])

    def xor(values):
        return reduce(lambda a, b: f"{combine}({a}, {b})", values)

    # The XOR of all tags encodes the index of the last writer. A writer
    # owns its tag bank and can read all other banks at its write address.
    for i in range(writes):
        addr = ports[f"writes_{i}_address"]
        if banks > 1:
            others = [read(f"tag{j}", addr, f"old{i}_{j}") for j in range(banks) if j != i]
        body.append(f"when ({ports[f'writes_{i}_valid']}) {{")
        write(f"data{i % banks}", addr, ports[f"writes_{i}_data"], f"write{i}")
        if banks > 1:
            write(f"tag{i}", addr, xor([f"{i}.U({location_bits}.W)", *others]), f"update{i}")
        body.append("}")
    for i in range(reads):
        addr = ports[f"read_{i}_cmd_payload"]
        values = [read(f"data{j}", addr, f"val{i}_{j}") for j in range(banks)]
        selected = values[0]
        if banks > 1:
            tag = xor([read(f"tag{j}", addr, f"sel{i}_{j}") for j in range(banks)])
            for j in range(1, banks):
                selected = f"mux(eq({tag}, {j}.U({location_bits}.W)), {values[j]}, {selected})"
        dst = f"io_reads_{i}_data"
        if ports[dst] != f"read_{i}_rsp":
            raise ValueError("Unsupported read response map")
        body.append(f"{dst} := {selected}")
    return "\n  ".join(body) + "\n}\n"


def generate(work, src, options):
    params = (src / "Param.scala").read_text()
    regfile = (src / "regfile/RegFileMem.scala").read_text()
    ram = (src / "compat/MultiportRam.scala").read_text().split("case class RamAsyncMwXor", 1)[1].split("\n}", 1)[0]
    ops = set(re.findall(r"reduceBalancedTree\(_ (.) _\)", ram))
    if ops != {"^"}:
        raise ValueError("Unsupported location encoding")
    # Only simple integer/Boolean scopt actions are needed for the regfiles.
    env = {}
    for name, init in re.findall(r"var (regFile\w+) = (true|false)", params):
        env[name] = init == "true"
    for opt, block in re.findall(r'opt\[\w+\]\("([\w-]+)"\) action \{ \(v, c\) => ([^}]+)\}', params):
        if opt in options:
            for name, value in re.findall(r"(\w+) = (true|false|v)\b", block):
                env[name] = options[opt] if value == "v" else value == "true"
    if env["regFileSync"] or not env["withRvd"] or not env["withRvf"]:
        raise ValueError("Expected the dual-lane asynchronous RV64D plugin set")
    lanes, width = int(env["lanes"]), int(env["xlen"])
    if (lanes, width) != (2, 64):
        raise ValueError("Plugin topology differs from the pinned Vexii execution lanes")
    specs = re.findall(r"new regfile.RegFilePlugin\(\s*spec = riscv.(\w+),\s*physicalDepth = (\d+)", params)
    if [s for s, _ in specs] != ["IntRegFile", "FloatRegFile"]:
        raise ValueError("Unsupported register file plugins")
    for (spec, depth), (name, writes, reads) in zip(specs, [("RegFileMem", lanes, lanes*2), ("RegFileMem_1", 1, 3)]):
        if int(depth) != 32:
            raise ValueError(f"Unsupported {spec} depth")
        ports = lower_ports(regfile, writes, reads)
        program = register_file(name, width, int(depth), writes, reads, ports, env["regFileDualPortRam"], "xor")
        (work / (name + ".nch")).write_text(program)
