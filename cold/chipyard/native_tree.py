"""Serialize a single set of platform properties into DTS and flattened DTB v17."""

import struct
from pathlib import Path


def platform(tiles, memory_bytes=0x10000000, peripheral=None):
    cpus = {"#address-cells": 1, "#size-cells": 0, "timebase-frequency": 100000000}
    local, external = [], []
    scratch = tiles[0].startswith("sodor")
    for i, tile in enumerate(tiles):
        isa = "rv32i" if scratch else "rv32imc" if tile == "ibex" else "rv64imafdc"
        cpu = {"device_type": "cpu", "reg": i, "status": "okay", "compatible": "riscv",
               "riscv,isa": isa + "_zicsr_zifencei", "clock-frequency": 100000000}
        if isa.startswith("rv64"):
            cpu["mmu-type"] = "riscv,sv39"
        cpu["interrupt-controller"] = {
            "phandle": i + 1, "#interrupt-cells": 1, "#address-cells": 0,
            "interrupt-controller": None, "compatible": "riscv,cpu-intc",
        }
        cpus[f"cpu@{i:x}"] = cpu
        local += [i + 1, 3, i + 1, 7]
        external += [i + 1, 11]
        if isa.startswith("rv64"):
            external += [i + 1, 9]
    tree = {
        "#address-cells": 1, "#size-cells": 1, "model": "Formal Chisel native system",
        "compatible": "formal-chisel,native", "cpus": cpus,
        "memory@80000000": {"device_type": "memory", "reg": [0x80000000, 0x40000 if scratch else memory_bytes]},
        "soc": {
            "#address-cells": 1, "#size-cells": 1, "compatible": "simple-bus", "ranges": None,
            "rom@10000": {"compatible": "sifive,rom0", "reg": [0x10000, 0x10000]},
            "clint@2000000": {"compatible": "riscv,clint0", "reg": [0x2000000, 0x10000],
                              "interrupts-extended": local},
            "interrupt-controller@c000000": {
                "compatible": "riscv,plic0", "reg": [0xc000000, 0x4000000],
                "#interrupt-cells": 1, "#address-cells": 0, "interrupt-controller": None,
                "riscv,ndev": 1, "interrupts-extended": external,
            },
        },
    }
    if peripheral:
        base = peripheral["address"]
        tree["soc"][f"peripheral@{base:x}"] = {
            "compatible": "formal-chisel," + peripheral["top"].lower(), "reg": [base, 4096],
        }
    return tree


def serialize(root):
    tree, names, offsets = bytearray(), bytearray(), {}
    lines = ["/dts-v1/;", ""]

    def cells(*values):
        return struct.pack(f">{len(values)}I", *values)

    def append(data):
        tree.extend(data + bytes(-len(data) % 4))

    def node(name, props, indent):
        label = f"intc{props['phandle']}: " if "phandle" in props else ""
        lines.append(indent + label + (name or "/") + " {")
        tree.extend(cells(1))
        append(name.encode() + b"\0")
        for key, val in props.items():
            if isinstance(val, dict):
                node(key, val, indent + "  ")
                continue
            if key not in offsets:
                offsets[key] = len(names)
                names.extend(key.encode() + b"\0")
            if val is None:
                data, literal = b"", ""
            elif isinstance(val, str):
                data, literal = val.encode() + b"\0", f' = "{val}"'
            else:
                values = [val] if isinstance(val, int) else val
                data = cells(*values)
                refs = key == "interrupts-extended"
                literal = " = <" + " ".join(
                    f"&intc{x}" if refs and i % 2 == 0 else hex(x) for i, x in enumerate(values)
                ) + ">"
            lines.append(f"{indent}  {key}{literal};")
            tree.extend(cells(3, len(data), offsets[key]))
            append(data)
        tree.extend(cells(2))
        lines.append(indent + "};")

    node("", root, "")
    tree.extend(cells(9))
    start = 40 + 16  # header plus empty reservation map
    strings = start + len(tree)
    header = cells(0xd00dfeed, strings + len(names), start, strings, 40, 17, 16, 0, len(names), len(tree))
    return "\n".join(lines) + "\n", header + bytes(16) + tree + names


def write_tree(out: Path, tiles: list[str], memory_bytes=0x10000000, peripheral=None):
    dts, dtb = serialize(platform(tiles, memory_bytes, peripheral))
    (out / "system.dts").write_text(dts)
    (out / "system.dtb").write_bytes(dtb)
    # RV32 and RV64. Pass a0=mhartid, a1=DTB and jump to 0x80000000.
    entry = 128 if tiles[0] == "ibex" else 0
    image = bytearray(struct.pack("<I", 0x6f) * ((entry + 128) // 4))
    struct.pack_into("<6I", image, entry, 0xf1402573, 0x597, 0x07c58593, 0x00100293, 0x01f29293, 0x28067)
    if len(image) + len(dtb) > 65536:
        raise ValueError("DTB exceeds boot ROM capacity")
    (out / "bootrom.bin").write_bytes(image + dtb)
