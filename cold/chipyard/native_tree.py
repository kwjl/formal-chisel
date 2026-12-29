"""Serialize a single set of platform properties into DTS and flattened DTB v17."""

import re
import struct
from pathlib import Path


def platform(tiles, memory_bytes=0x10000000, peripheral=None, *, adapters=None):
    adapters = adapters or {}
    cpus = {"#address-cells": 1, "#size-cells": 0, "timebase-frequency": 100000000}
    local, external = [], []
    scratch = tiles[0] not in adapters and tiles[0].startswith("sodor")
    for i, tile in enumerate(tiles):
        if tile in adapters:
            isa, supervisor = adapters[tile]["isa"], adapters[tile].get("supervisor", False)
        else:
            isa = "rv32i" if scratch else "rv32imc" if tile == "ibex" else "rv64imafdc"
            supervisor = isa.startswith("rv64")
        cpu = {"device_type": "cpu", "reg": i, "status": "okay", "compatible": "riscv",
               "riscv,isa": isa + "_zicsr_zifencei", "clock-frequency": 100000000}
        if supervisor:
            cpu["mmu-type"] = "riscv,sv39"
        cpu["interrupt-controller"] = {
            "phandle": i + 1, "#interrupt-cells": 1, "#address-cells": 0,
            "interrupt-controller": None, "compatible": "riscv,cpu-intc",
        }
        cpus[f"cpu@{i:x}"] = cpu
        local += [i + 1, 3, i + 1, 7]
        external += [i + 1, 11]
        if supervisor:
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


def reset_offsets(tiles, adapters):
    adapters = adapters or {}
    offsets = [adapters[t]["bootOffset"] if t in adapters else (128 if t == "ibex" else 0)
               for t in tiles]
    if not offsets or not set(offsets) <= {0, 128}:
        raise ValueError("Unsupported CPU boot offset")
    return offsets


def boot_image(tiles, dtb, adapters=None):
    """Run the same RV32/RV64 handoff from every CPU's reset entry."""
    entries = set(reset_offsets(tiles, adapters))
    dtb_offset = max(entries) + 128
    if dtb_offset + len(dtb) > 65536:
        raise ValueError("DTB exceeds boot ROM capacity")
    image = bytearray(struct.pack("<I", 0x6f) * (dtb_offset // 4))
    for entry in entries:
        # a0=mhartid. AUIPC at entry+4 plus this ADDI displacement
        # places the shared DTB address in a1. Jump to 0x80000000.
        addi = 0x58593 | ((dtb_offset - (entry + 4)) << 20)
        struct.pack_into("<6I", image, entry, 0xf1402573, 0x597, addi, 0x00100293, 0x01f29293, 0x28067)
    return bytes(image) + dtb


def plic_targets(dtb):
    """Extract (phandle, interrupt) pairs from the serialized native PLIC node."""
    start, strings = struct.unpack_from(">II", dtb, 8)
    node = struct.pack(">I", 1) + b"interrupt-controller@c000000\0"
    pos = (dtb.index(node, start, strings) + len(node) + 3) & ~3
    while pos + 12 <= strings <= len(dtb):
        tag, size, name = struct.unpack_from(">III", dtb, pos)
        pos += 12
        if tag != 3 or pos + size > strings:
            break
        if dtb.startswith(b"interrupts-extended\0", strings + name):
            if not size or size % 8:
                break
            return list(struct.iter_unpack(">II", dtb[pos:pos + size]))
        pos += (size + 3) & ~3
    raise ValueError("Malformed PLIC interrupt map in device tree")


def adapter_proof(tiles, adapters, image, sv):
    """Bind the CPU reset entries and the dense PLIC map to the emitted design."""
    offsets = reset_offsets(tiles, adapters)
    start = max(offsets) + 128
    dtb = image[start:]
    if (len(dtb) < 40 or struct.unpack_from(">II", dtb) != (0xd00dfeed, len(dtb)) or
            image != boot_image(tiles, dtb, adapters)):
        raise ValueError("Incorrect CPU reset code or device tree placement")
    # boot_image checks the six-instruction skeleton. Take the ADDI
    # immediates from the image itself for Lean's AUIPC displacement check.
    jumps = [(pc, struct.unpack_from("<I", image, pc + 8)[0] >> 20) for pc in sorted(set(offsets))]
    count = len(tiles)
    # Wiring.tile_routes compares every resolved SUPERVISOR_MASK bit
    # to the same per-hart contract on the split-phase fabric.
    mask = sum(1 << i for i, t in enumerate(tiles)
               if t not in adapters or adapters[t].get("supervisor"))
    if sv is not None:  # legacy blocking archive
        instances = re.findall(
            r"NativeDevices #\(\.N\((\d+)\), \.SUPERVISOR_MASK\((\d+)'b([01]+)\)\) devices \(", sv)
        if instances != [(str(count), str(count), f"{mask:0{count}b}")]:
            raise ValueError("Incorrect CPU supervisor context mask")
    targets = plic_targets(dtb)
    return f"""
namespace CPUAdapters
def resetOffsets : List Nat := {offsets}
def handoffs : List (Nat × Nat) := {jumps}
theorem reset_handoff :
    resetOffsets.length = {count} ∧
    resetOffsets.all (fun pc => handoffs.any (fun j =>
      decide (pc = j.1 ∧ j.2 < 2048 ∧ pc + 4 + j.2 = {start}))) = true ∧
    {start} + {len(dtb)} ≤ 65536 := by decide

-- PLIC context 0 is the first hart's machine interrupt. Each mask bit
-- inserts its supervisor interrupt immediately after the machine one.
def contexts : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | n+1, hart, mask =>
      (hart, 11) :: ((if mask % 2 = 1 then [(hart, 9)] else []) ++
                     contexts n (hart + 1) (mask / 2))
def interruptsExtended : List (Nat × Nat) := {targets}
theorem plic_routing :
    {mask} < 2^{count} ∧ contexts {count} 1 {mask} = interruptsExtended := by decide
end CPUAdapters
"""


def write_tree(out: Path, tiles: list[str], memory_bytes=0x10000000, peripheral=None, *, adapters=None):
    dts, dtb = serialize(platform(tiles, memory_bytes, peripheral, adapters=adapters))
    (out / "system.dts").write_text(dts)
    (out / "system.dtb").write_bytes(dtb)
    (out / "bootrom.bin").write_bytes(boot_image(tiles, dtb, adapters))
