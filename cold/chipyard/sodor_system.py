"""Elaborate Sodor, scratchpad, ROM and MMIO adapters as one native Chisel design."""

import shutil
import struct
import subprocess
import tempfile
from pathlib import Path

import sodor
from sources import ROOT, source

HERE = Path(__file__).resolve().parent


def generator(tree: Path, stages: int, ports: int, rom: bytes, bus: dict) -> str:
    if bus["addressBits"] != 32 or bus["beatBytes"] != 16 or len(bus["tiles"]) != 1:
        raise ValueError("Sodor requires one hart, 32-bit addresses and 128-bit MMIO beats")
    scratch, boot, *devices = bus["regions"]
    if not devices:
        raise ValueError("Missing Sodor MMIO regions")
    if not 0 < len(rom) <= boot["mask"] + 1:
        raise ValueError("Sodor ROM must fit in the negotiated boot region")
    if stages == 0 and ports != 1:
        raise ValueError("Sodor UCode has one memory port")

    def select(region, address):
        base, mask = region["base"], region["mask"]
        bits = mask.bit_length()
        if not 3 <= bits < 32 or base & mask or mask != (1 << bits) - 1:
            raise ValueError(f"Sodor requires aligned power-of-two regions: {region}")
        return f"({address}(31, {bits}) === {base >> bits}.U)"

    top = sodor.core_name(stages, ports)
    words = struct.iter_unpack("<I", rom + bytes(-len(rom) % 4))
    tile = (HERE / "SodorSystem.scala").read_text()
    tile = tile.replace("SodorCoreType", top).replace("SodorPortCount", str(ports))
    tile = tile.replace("SodorSynchronous", "true" if stages == 3 else "false")
    tile = tile.replace("SodorResetVector", str(boot["base"]))
    tile = tile.replace("SodorScratchWords", str((scratch["mask"] + 1) // 4))
    tile = tile.replace("SodorScratchMSB", str(scratch["mask"].bit_length() - 1))
    tile = tile.replace("SodorRomMSB", str(boot["mask"].bit_length() - 1))
    tile = tile.replace("SodorScratchSelect", select(scratch, "a"))
    tile = tile.replace("SodorRomSelect", select(boot, "a"))
    tile = tile.replace("SodorDeviceSelect", " || ".join(select(d, "addr") for d in devices))
    tile = tile.replace("SodorBootWords", ",\n    ".join(f"{word}.U(32.W)" for word, in words))
    return sodor.generator(tree, stages, ports) + "\n" + tile


# The generic peripheral block is SV. Only the structural foreign-module
# boundary and the physical hart ID binding live outside Chisel.
SYSTEM = """module NativeSystem(
  input wire clock, reset, external_irq,
  input wire [31:0] preload_address, preload_data,
  input wire [3:0] preload_mask,
  output wire [31:0] preload_rdata
);
  wire msip, mtip, meip, valid, error;
  wire [31:0] address;
  wire [127:0] wdata, rdata;
  wire [15:0] wmask;

  SodorSystem tile (
    .clock(clock), .reset(reset), .io_hartid(32'd0),
    .io_interrupt_msip(msip), .io_interrupt_mtip(mtip), .io_interrupt_meip(meip),
    .io_preload_address(preload_address), .io_preload_data(preload_data),
    .io_preload_mask(preload_mask), .io_preload_rdata(preload_rdata),
    .io_device_valid(valid), .io_device_address(address), .io_device_wdata(wdata),
    .io_device_wmask(wmask), .io_device_rdata(rdata), .io_device_error(error)
  );
  NativeDevices #(.N(1)) devices (
    .clock(clock), .reset(reset), .external_irq(external_irq),
    .msip(msip), .mtip(mtip), .meip(meip), .seip(),
    .valid(valid), .address(address), .wdata(wdata), .wmask(wmask),
    .rdata(rdata), .error(error)
  );
endmodule
"""


def build(out: Path, stages: int, ports: int, *, bus: dict, profile: str = "fast") -> str:
    if profile not in {"fast", "icarus"}:
        raise ValueError(f"Invalid CIRCT profile {profile}")
    tree = source(*sodor.PIN)
    code = generator(tree, stages, ports, (out / "bootrom.bin").read_bytes(), bus)
    util = ROOT / ".tools/upstream/chisel/src/chisel3/util"
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "SodorSystem.scala"
        events = Path(tmp) / "SodorSystem.fcb"
        path.write_text(code)
        subprocess.run([sodor.TOOLS / "chisel", "--generate", events, "SodorSystem", path,
                        util / "Counter.scala", util / "Decoupled.scala"], check=True)
        subprocess.run([sodor.TOOLS / "direct", events, profile], cwd=out, check=True)
    shutil.copyfile(tree / "LICENSE", out / "LICENSE.sodor")
    shutil.copyfile(HERE / "NativeDevices.sv", out / "NativeDevices.sv")
    (out / "NativeSystem.sv").write_text(SYSTEM)
    with (out / "filelist.f").open("a") as f:
        f.write("NativeDevices.sv\nNativeSystem.sv\n")
    return "NativeSystem"
