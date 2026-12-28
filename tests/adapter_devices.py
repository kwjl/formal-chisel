"""Compare the mixed CPU interrupt map with RTL and decode both reset handoffs."""

import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "cold/chipyard"
sys.path.insert(0, str(HERE))

import native_tree
from sources import circt_verilog

ADAPTERS = {
    "Word32": {"isa": "rv32imc", "bootOffset": 128},
    "Word64": {"isa": "rv64im", "bootOffset": 0},
}


def test_boot(out, tiles, entries):
    native_tree.write_tree(out, tiles, adapters=ADAPTERS)
    image = (out / "bootrom.bin").read_bytes()
    dtb = (out / "system.dtb").read_bytes()
    for pc in entries:
        hart, auipc, addi, li, slli, jr = struct.unpack_from("<6I", image, pc)
        assert (hart, auipc, addi & 0xfffff) == (0xf1402573, 0x597, 0x58593)
        assert (li, slli, jr) == (0x00100293, 0x01f29293, 0x28067)
        start = pc + 4 + (addi >> 20)
        assert start == max(entries) + 128 and image[start:] == dtb
    if 0 not in entries:
        assert image[:128] == struct.pack("<I", 0x6f) * 32


def test_proof(out, tiles):
    count = len(tiles)
    mask = "".join("1" if tile in ("rocket", "boom") else "0" for tile in reversed(tiles))
    sv = f"NativeDevices #(.N({count}), .SUPERVISOR_MASK({count}'b{mask})) devices ("
    image = (out / "bootrom.bin").read_bytes()
    code = native_tree.adapter_proof(tiles, ADAPTERS, image, sv)
    path = out / "Boot.lean"
    path.write_text("import Std\nnamespace NativeSystem\n" + code + "end NativeSystem\n")
    binary = ROOT / ".tools/lean/bin/lean"
    lean = os.getenv("LEAN") or (binary if binary.is_file() else "lean")
    subprocess.run([lean, "-DwarningAsError=true", path], check=True)

    wrong = bytearray(image)
    wrong[10] ^= 0x10  # corrupt the first handoff's ADDI immediate
    for rom, wrapper in [(bytes(wrong), sv), (image, sv.replace("'b" + mask, "'b" + "1" * count))]:
        try:
            native_tree.adapter_proof(tiles, ADAPTERS, rom, wrapper)
        except ValueError:
            continue
        raise AssertionError("Accepted an incorrect DTB pointer or PLIC route")

    # Independently tamper with the serialized interrupt type. Lean must
    # reject it even if the platform's byte-for-byte DTB check is skipped.
    if count == 5:
        tree = native_tree.platform(tiles, adapters=ADAPTERS)
        tree["soc"]["interrupt-controller@c000000"]["interrupts-extended"][1] = 9
        bad = native_tree.boot_image(tiles, native_tree.serialize(tree)[1], ADAPTERS)
        path.write_text("import Std\n" + native_tree.adapter_proof(tiles, ADAPTERS, bad, sv))
        rejected = subprocess.run([lean, path], text=True, capture_output=True, check=False)
        assert rejected.returncode > 0 and "is false" in rejected.stdout + rejected.stderr


def test_contexts(out):
    tiles = ["Word32", "rocket", "Word64", "boom", "Word32"]
    tree = native_tree.platform(tiles, adapters=ADAPTERS)
    test_boot(out, tiles, [0, 128])
    test_proof(out, tiles)
    cpus = tree["cpus"]
    for h, isa in enumerate(["rv32imc", "rv64imafdc", "rv64im", "rv64imafdc", "rv32imc"]):
        cpu = cpus[f"cpu@{h}"]
        assert cpu["riscv,isa"] == isa + "_zicsr_zifencei"
        assert cpu.get("mmu-type") == ("riscv,sv39" if h in (1, 3) else None)
    interrupts = tree["soc"]["interrupt-controller@c000000"]["interrupts-extended"]
    assert interrupts == [1, 11, 2, 11, 2, 9, 3, 11, 4, 11, 4, 9, 5, 11]
    args = []
    for i, (phandle, irq) in enumerate(zip(interrupts[::2], interrupts[1::2])):
        enabled = 1 << (phandle - 1)
        args.append(f"+ctx{i}={enabled if irq == 11 else enabled << 5}")
    rtl = HERE / "NativeDevices.sv"
    subprocess.run([circt_verilog(), "--ir-hw", "--top=NativeDevices", "-G", "N=5",
                    "-G", "SUPERVISOR_MASK=10", rtl, "-o", os.devnull], check=True)
    subprocess.run(["iverilog", "-g2012", "-s", "test", "-o", out / "sim", rtl,
                    Path(__file__).with_suffix(".sv")], check=True)
    subprocess.run(["vvp", out / "sim", *args], check=True, timeout=10)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        test_boot(out, ["rocket", "boom"], [0])
        test_boot(out, ["ibex"], [128])
        test_boot(out, ["Word32", "Word32"], [128])
        test_boot(out, ["Word64", "rocket"], [0])
        test_contexts(out)
        large = ["boom", "Word32"] * 32
        test_boot(out, large, [0, 128])
        test_proof(out, large)
        print("PASS mixed RV32/RV64 reset PCs, DTB handoff, ISA, MMU and Lean proofs")
