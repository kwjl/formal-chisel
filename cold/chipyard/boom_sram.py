"""Lower the deterministic BOOM memory reset to per-lane validity.

Only the reviewed CIRCT memory templates are accepted. The payload has
its original addressed writes. The small validity vectors are resettable
flops, separate from the inferred payload memory.
"""
from dataclasses import dataclass
import re


@dataclass(frozen=True)
class Memory:
    prefix: str
    depth: int
    width: int
    clock: str
    writes: tuple
    reads: tuple
    lane_bits: int

    @property
    def lanes(self):
        return self.width // self.lane_bits

    def lower(self):
        lines = [self.prefix]
        for lane in range(self.lanes):
            lines.append(f"  var logic [{self.depth - 1}:0] fcValid_{lane};\n")
        edge = f"  always @(posedge {self.clock}) begin\n"
        end = "  end // always @(posedge)\n"
        lines.append(edge)
        for cond, addr, target, data, lane in self.writes:
            lines.append(f"    if ({cond})\n      Memory[{addr}]{target} <= {data};\n")
        lines.extend([end, edge, "    if (fcClear) begin\n"])
        for lane in range(self.lanes):
            lines.append(f"      fcValid_{lane} <= '0;\n")
        lines.append("    end else begin\n")
        for cond, addr, target, data, lane in self.writes:
            lines.append(f"      if ({cond})\n        fcValid_{lane}[{addr}] <= 1'b1;\n")
        lines.extend(["    end\n", end])
        for output, enabled, addr in self.reads:
            mask = ", ".join(f"{{{self.lane_bits}{{fcValid_{i}[{addr}]}}}}"
                             for i in reversed(range(self.lanes)))
            lines.append(f"  assign {output} = {enabled} ? (Memory[{addr}] & {{{mask}}}) : {self.width}'bx;\n")
        return "".join(lines) + "endmodule\n\n"


def parse(source):
    decl = re.search(r"^  var logic (?:\[(\d+):0\] )?Memory\[0:(\d+)\];$", source, re.M)
    if not decl:
        raise ValueError("missing memory declaration")
    width, depth = int(decl[1] or 0) + 1, int(decl[2]) + 1
    body = re.fullmatch(
        r"(.*)  always @\(posedge (\w+)\) begin\n    if \(fcClear\) begin\n"
        r"      Memory <= '\{default:'0\};\n    end else begin\n(.*?)"
        r"  end // always @\(posedge\)\n  end // fcClear\n(.*?)endmodule\n\n",
        source, re.S)
    if not body or body[1].count("Memory") != 1 or "fcValid_" in source:
        raise ValueError("unrecognized deterministic memory")
    writes, reads = [], []
    lane_bits = None
    remaining = body[3]
    while remaining:
        write = re.match(r"    if \(([^\n]+)\)\n      Memory\[(\w+)\]"
                         r"(\[32'h([\dA-F]+) \+: (\d+)\])? <= ([^;\n]+);\n", remaining)
        if not write:
            raise ValueError("unrecognized memory write")
        low, bits = int(write[4] or "0", 16), int(write[5] or width)
        if (not bits or width % bits or low % bits or low + bits > width
                or lane_bits not in (None, bits)):
            raise ValueError("misaligned write lane")
        lane_bits = bits
        writes.append((write[1], write[2], write[3] or "", write[6], low // bits))
        remaining = remaining[write.end():]
    remaining = body[4]
    while remaining:
        read = re.match(r"  assign (\w+) = ([^?\n]+) \? Memory\[(\w+)\] : (\d+)'bx;\n", remaining)
        if not read or int(read[4]) != width:
            raise ValueError("unrecognized memory read")
        reads.append((read[1], read[2], read[3]))
        remaining = remaining[read.end():]
    if not reads or not writes or {w[-1] for w in writes} != set(range(width // lane_bits)):
        raise ValueError("incomplete memory ports")
    return Memory(body[1], depth, width, body[2], tuple(writes), tuple(reads), lane_bits)


def lower_split(logical):
    result = logical.copy()
    for name, data in logical.items():
        if b"Memory <= '{default:'0}" in data:
            result[name] = parse(data.decode()).lower().encode()
    return result
