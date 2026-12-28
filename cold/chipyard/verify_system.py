"""Check the emitted ChipyardSystem and construct a proof from its ID wiring."""

import os
import re
import subprocess
from pathlib import Path

from sources import ROOT, circt_verilog


def routed_ids(sv: str, width: int, count: int) -> list[int]:
    """Trace the pinned firtool output from each PRCI domain back to a literal."""
    def module(name):
        body, = re.findall(rf"^module {name}\(.*?^endmodule", sv, re.M | re.S)
        return body

    top = module("ChipyardSystem")
    (name, outputs), = re.findall(r"^  (\w+) tileHartIdNexusNode \((.*?)\);", top, re.M | re.S)
    nexus = module(name)
    bits = rf"\[{width - 1}:0\]"
    constants = dict(re.findall(rf"wire +{bits} +(outputs_\d+) = {width}'h([0-9A-Fa-f]+);", nexus))
    ports = dict(re.findall(r"assign (auto_out\w*) = (outputs_\d+);", nexus))
    nets = {net: port for port, net in re.findall(r"\.(auto_out\w*)\s*\((\w+)\)", outputs)}
    if len(constants) != count or len(ports) != count or len(nets) != count:
        raise ValueError("Incomplete hart ID nexus")
    ids = []
    for tile in re.findall(r"^  TilePRCIDomain\w* tile_prci_domain\w* \((.*?)\);", top, re.M | re.S):
        net, = re.findall(r"\.\w+_hartid_in\s*\((\w+)\)", tile)
        ids.append(int(constants[ports[nets[net]]], 16))
    if ids != list(range(count)):
        raise ValueError(f"Incorrect hart IDs at tile inputs: {ids}")
    return ids


def check_rom(sv: str, core: str, dtb: bytes):
    """Recover TLROM's little-endian words from firtool's descending packed array."""
    body, = re.findall(r"^module TLROM\(.*?^endmodule", sv, re.M | re.S)
    words = re.findall(r"64'h([0-9a-fA-F]+)", body.split("};")[0])
    rom = b"".join(int(word, 16).to_bytes(8, "little") for word in reversed(words))
    entry = 128 if core == "ibex" else 0
    start = entry + 128
    if not dtb.startswith(bytes.fromhex("d00dfeed")) or rom[start:start + len(dtb)] != dtb:
        raise ValueError("Boot ROM does not contain the expected device tree")
    if core.startswith("sodor") or core in ("ibex", "shuttle", "shuttle3", "cva6", "vexii"):
        # csrr a0,mhartid / auipc+addi a1,dtb / li+slli t0,0x80000000 / jr t0
        program = [0xf1402573, 0x597, 0x07c58593, 0x00100293, 0x01f29293, 0x28067]
        if rom[entry:entry + 24] != b"".join(i.to_bytes(4, "little") for i in program):
            raise ValueError(f"Incorrect {core} boot program")
    if core == "ibex":
        for port, value in (("boot_addr_i", "32'h10000"), ("DM_HALT_ADDR", "2048"),
                            ("DM_EXCEPTION_ADDR", "2056")):
            if not re.search(rf"\.{port}\s*\({value}\)", sv):
                raise ValueError(f"Unexpected Ibex {port}")
    return rom


def certificate(out: Path, core: str, count: int) -> str:
    width, *configured = map(int, (out / "harts.txt").read_text().split())
    dts = (out / "system.dts").read_text()
    cpus = [int(v, 16) for v in re.findall(r"\bcpu@([0-9a-fA-F]+)\s*\{", dts)]
    if sorted(configured) != list(range(count)) or sorted(cpus) != sorted(configured):
        raise ValueError("CDE, DTS and requested hart IDs disagree")
    sv = (out / "ChipyardSystem.sv").read_text()
    required = {"ChipyardSystem", "TLROM", "CLINT", "TLPLIC", "TLDebugModule"}
    if core.startswith("sodor"):
        required.update(["SodorTile", "SodorScratchpadAdapter", "Core", "DatPath", "CtlPath"])
        required.add("SyncScratchPadMemory" if core.startswith("sodor3") else "AsyncScratchPadMemory")
        if core == "sodor3-single":
            required.add("SodorMemArbiter")
    else:
        required.add("InclusiveCache")
        if core in ("boom", "boom3", "mixed"):
            required.update(["BoomTile", "BoomCore"])
        if core in ("rocket", "mixed"):
            required.update(["RocketTile", "Rocket"])
        if core in ("shuttle", "shuttle3"):
            required.update(["ShuttleTile", "ShuttleCore"])
        if core == "ibex":
            required.update(["IbexTile", "ibex_core"])
        if core == "cva6":
            required.update(["CVA6Tile", "ariane"])
        if core == "vexii":
            required.update(["VexiiRiscvTile", "VexiiRiscvTilelink", "VexiiRiscv"])
    missing = required.difference(re.findall(r"^\s*module\s+(\w+)", sv, re.M))
    if missing:
        raise ValueError(f"Missing system modules {sorted(missing)}")
    check_rom(sv, core, (out / "system.dtb").read_bytes())
    ids = routed_ids(sv, width, count)
    return (ROOT / "formal/HartId.lean").read_text() + f"""
namespace Chipyard

def routed : List Nat := {ids}
theorem wiring : routed = List.range {count} := by decide
theorem unique (i j : Fin {count}) (h : i ≠ j) :
    BitVec.ofNat {width} (routed[i.val]?.getD 0) ≠
    BitVec.ofNat {width} (routed[j.val]?.getD 0) := by
  rw [wiring]
  simpa [List.getElem?_range, i.isLt, j.isLt] using
    HartId.distinct (w := {width}) (by decide) i j h

end Chipyard
"""


def check(out: Path, core: str, count: int) -> str:
    proof = certificate(out, core, count)
    # Select the synthesizable branch of Rocket's plusarg_reader.
    subprocess.run([circt_verilog(), "--ir-moore", "-DSYNTHESIS", "--top=ChipyardSystem",
                    "@filelist.f", "-o", os.devnull], cwd=out, check=True)
    return proof
