"""Native VexiiRiscv TileLink generator for Chipyard's fixed two-lane plugin set."""

import json
import re
import shutil
import subprocess
from pathlib import Path

from sources import ROOT, source
from vexii_sources import SPINAL, VEXII, WRAPPER
from . import components, datapath, decoding, pipeline, predictor, regfile

HERE = Path(__file__).resolve().parent
TOOLS = ROOT / ".tools/cold"


def wrapper():
    return source(*WRAPPER) / "src/main/scala/vexiiriscv"


def client():
    """Evaluate the two client ranges and the width widget at the master node."""
    tile = (wrapper() / "VexiiRiscvTile.scala").read_text()
    node = tile.split("val memNode = TLClientNode(", 1)[1].split("tlMasterXbar.node", 1)[0]
    ranges = re.findall(r"sourceId = IdRange\((\d+), (\d+)\)(,\s*supportsProbe = TransferSizes)?", node)
    (start, split, uncached), (base, end, coherent) = ranges
    width, = re.findall(r"TLWidthWidget\((\d+)\) := memNode", tile)
    if start != "0" or split != base or uncached or not coherent or not 0 < int(base) < int(end):
        raise ValueError("Incompatible Vexii client partitions")
    return dict(beatBytes=int(width), endSourceId=int(end), probeSource=int(base),
                sourceBits=(int(end) - 1).bit_length())


def pma(regions):
    """Specialize three Chisel access checks to the negotiated memory map."""
    ports, logic = [], []
    for name in ("fetch", "cached", "uncached"):
        ports += [f"val {name} = Input(UInt(32.W))", f"val {name}_io = Output(Bool())",
                  f"val {name}_fault = Output(Bool())"]

        def hit(r):
            shift = r["mask"].bit_length()
            if r["mask"] + 1 != 1 << shift or r["base"] & r["mask"]:
                raise ValueError("Expected an aligned PMA range")
            return f"(io.{name}(31,{shift}) === {r['base'] >> shift}.U)"

        main = [hit(r) for r in regions if r["kind"] == "TRACKED"]
        allowed = [hit(r) for r in regions if name != "fetch" or r["executable"]]
        if name == "cached":
            allowed = main
        if not main or not allowed:
            raise ValueError("No bootable Vexii memory map")
        logic += [f"io.{name}_io := !({' || '.join(main)})",
                  f"io.{name}_fault := !({' || '.join(allowed)})"]
    return "\n".join(["import chisel3._", "class VexiiPma extends Module {",
                      "  val io = IO(new Bundle {", *("    " + p for p in ports),
                      "  })", *("  " + s for s in logic), "}", ""])


def tile(bus):
    """Lower the Chipyard tile's scalar assignments and conditional A-mask."""
    text = (wrapper() / "VexiiRiscvTile.scala").read_text().split("class VexiiRiscvTileModuleImp", 1)[1]
    manager = (HERE.parent / "NativeCoherence.sv").read_text().split(");", 1)[0]
    decl = ["input clock: Clock", "input reset: U1", "input auto_hartid_in: U10",
            "input auto_reset_vector_in: U32"]
    interrupts = [f"auto_int_local_in_{k}" for k in ("0_0", "1_0", "1_1", "2_0", "3_0")]
    decl.extend(f"input {name}: U1" for name in interrupts)
    fields = re.findall(r"(input|output) wire \[N-1:0\](?:\[(\d+):0\])? (auto_buffer_out_\w+)", manager)
    for direction, high, name in fields:
        side = "output" if direction == "input" else "input"
        decl.append(f"{side} {name}: U{int(high or 0)+1}")

    def ref(name):
        if name.startswith("core.io."):
            return "core." + name[8:].replace(".", "_")
        if name.startswith("tl."):
            return "auto_buffer_out_" + name[3:].replace(".", "_")
        if m := re.fullmatch(r"ints\((\d+)\)", name):
            return interrupts[int(m[1])]
        return {"clock": "clock", "reset.asBool": "reset", "false.B": "0.U(1.W)",
                "outer.hartIdSinkNode.bundle": "pad(auto_hartid_in, 32)"}[name]

    driven = set()
    body = ["val core = Module(VexiiRiscvTilelink)"]
    for statement in text.splitlines():
        if " := " not in statement:
            continue
        dst, src = statement.strip().split(" := ")
        dst = ref(dst)
        if dst in driven:
            if dst != "auto_buffer_out_a_bits_mask" or src != "~(0.U(16.W))":
                raise ValueError("Unexpected conditional assignment")
            if "isOneOf(TLMessages.AcquireBlock, TLMessages. AcquirePerm)" not in text:
                raise ValueError("Expected Vexii Acquire mask")
            body.extend(["when (geq(core.mem_node_bus_a_payload_opcode, 6.U(3.W))) {",
                         f"  {dst} := 65535.U(16.W)", "}"])
            continue
        driven.add(dst)
        if src.endswith(" & ~((p(CacheBlockBytes) - 1).U(64.W))"):
            mask = (1 << bus["addressBits"]) - bus["maxTransfer"]
            value = f"and({ref(src.split()[0])}, {mask}.U(32.W))"
        else:
            value = ref(src)
        if dst.endswith("_size"):
            value = f"bits({value}, 2, 0)" if dst.startswith("core.") else f"pad({value}, 4)"
        elif dst.endswith("_param") and dst.startswith("core."):
            value = f"pad({value}, 3)"
        body.append(f"{dst} := {value}")
    return "class VexiiTile as VexiiTile {\n  " + "\n  ".join(decl + body) + "\n}\n"


def probe_proof(bus):
    expected = client()
    if any(e["probeSource"] != expected["probeSource"] or e["endSourceId"] != expected["endSourceId"]
           for e in bus["edges"][:-1]):
        raise ValueError("Vexii probe routed to the wrong TileLink client")
    base, end = expected["probeSource"], expected["endSourceId"]
    clients = bus["vexiiClients"]
    if not clients or any(c["width"] != expected["sourceBits"] for c in clients):
        raise ValueError("Unexpected Vexii memory source width")
    selector = (len(clients)-1).bit_length()
    shift = expected["sourceBits"]-selector
    spans = [(c["offset"],c["count"]) for c in clients]
    coherent, = [c for c in clients if c["coherent"]]
    if (coherent["offset"] != base or any(
            count <= 0 or offset != i << shift or count > 1 << shift or
            offset+count > (end if clients[i]["coherent"] else base)
            for i,(offset,count) in enumerate(spans))):
        raise ValueError("Invalid source routing inside Vexii")
    # The arbiter forms source by bitwise OR and selects the return port
    # with the upper selector bits. Check both directions for every local ID.
    routing = "\n".join(f"""
theorem vexii_route_{i} : ∀ j : Fin {count},
    ({offset} ||| j.val) >>> {shift} = {i} ∧
    ({offset} ||| j.val) % {1<<shift} = j.val ∧
    ({offset} ||| j.val) < {end if clients[i]["coherent"] else base} := by decide"""
        for i,(offset,count) in enumerate(spans))
    return f"""
{decoding.proof(ROOT, bus["integerOpcodes"])}
theorem vexii_clients : Platform.Separate {expected['sourceBits']} {spans} :=
  Platform.checked (by decide)
{routing}
theorem probe_partition : Platform.Separate {expected['sourceBits']} [(0, {base}), ({base}, {end-base})] :=
  Platform.checked (by decide)
"""


def build(work, out, boundary, bus, profile="fast"):
    work.mkdir(exist_ok=True)
    opts = (wrapper() / "VexiiRiscvBlackbox.scala").read_text()
    options = dict(re.findall(r'"--([\w-]+)(?:[= ]([^"]+))?"', opts))
    for flag in ("--reset-vector=0x10000", "--tl-sink-width=4"):
        if flag not in opts:
            raise ValueError("Unsupported Vexii plugin configuration")
    if (bus["beatBytes"] != boundary["beatBytes"] or bus["sinkBits"] != 4 or
            bus["maxTransfer"] != 64 or bus["addressBits"] != 32):
        raise ValueError("Incompatible Vexii bus")
    root = source(*VEXII) / "src/main/scala/vexiiriscv"
    lib = source(*SPINAL) / "lib/src/main/scala/spinal/lib"
    if not {"with-rva", "with-rvc", "with-late-alu"}.issubset(options):
        raise ValueError("Unsupported Vexii execution plugin set")
    predictor.generate(work, root, options)
    regfile.generate(work, root, options)
    datapath.decompress(work, root, options)
    datapath.load_store(work, root, options)
    bus["integerOpcodes"] = datapath.integer(work, root, options)
    for p in HERE.glob("*.nch"):
        if p.stem == "VexiiRiscv":
            (work / p.name).write_text(pipeline.elaborate(p.read_text(), root, lib, options))
        else:
            (work / p.name).symlink_to(p)
    bus["vexiiClients"] = components.generate(work, root, lib, options, bus)
    (work / "annotations.json").write_text("[]")
    (work / "Bundles.nch").write_text("")
    (work / "VexiiTile.nch").write_text(tile(bus))
    (work / "VexiiPma.scala").write_text(pma(bus["regions"]))
    subprocess.run([TOOLS / "chisel", work, work / "tile.fcb"], cwd=work, check=True)
    subprocess.run([TOOLS / "direct", work / "tile.fcb", profile], cwd=work, check=True)
    files = (work / "filelist.f").read_text().splitlines()
    (out / "VexiiTile.sv").write_text("".join((work / name).read_text() for name in files))
    (out / "vexii.json").write_text(json.dumps({"boundary": boundary, "regions": bus["regions"]}, indent=2))
    for lic in HERE.glob("LICENSE.*"):
        shutil.copyfile(lic, out / lic.name)
    shutil.copyfile(source(*WRAPPER) / "LICENSE", out / "LICENSE.wrapper")
    return boundary
