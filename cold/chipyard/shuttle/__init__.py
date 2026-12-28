"""Native elaboration for the two scalar WithNShuttleCores configurations."""

import json
import re
import subprocess
from pathlib import Path

from sources import ROOT, source

HERE = Path(__file__).resolve().parent
TOOLS = ROOT / ".tools/cold"
PIN = next(line.split() for line in (HERE.parent / "system.lock").read_text().splitlines()
           if line.startswith("shuttle "))


def _fetch_buffer(scala, rocket):
    """Desugar library calls outside the native Scala subset before interpretation."""
    src = (scala / "ifu/FetchBuffer.scala").read_text()
    utils = (scala / "util/Utils.scala").read_text()
    inst = (rocket / "rocket/Instructions.scala").read_text()
    lower = utils.split("object MaskLower", 1)[1].split("\n}", 1)[0].split("{", 1)[1]
    # Put the local helper in existing comment space to retain the
    # original source line numbers in assertion diagnostics.
    helper = lower.replace("def apply(", "def MaskLower(").strip()
    helper = re.sub(r"(\n\s+)(?=\(0 until)", "; ", helper).replace("\n", " ")
    src = src.replace("  // Input microops.", "  " + helper)

    def decode(match):
        names, operand = match.groups()
        parts = []
        for name in names.split(", "):
            pattern = re.search(r'def ' + name + r'\s+= BitPat\("b([?10]+)"\)', inst)[1]
            mask = int("".join("0" if x == "?" else "1" for x in pattern), 2)
            value = int(pattern.replace("?", "0"), 2)
            parts.append(f"(({operand} & {mask}.U) === {value}.U)")
        return " || ".join(parts)

    src = re.sub(r"Seq\(([A-Z, ]+)\).map\(_ === (io.enq.bits.exp_insts\(i\))\).orR", decode, src)

    # RocketCore.scala ImmGen at constant IMM_SB, including the implicit
    # zero low bit. The comparison in FetchBuffer is signed.
    inst_i = "io.enq.bits.exp_insts(i)"
    src = src.replace(f"ImmGen(IMM_SB, {inst_i})",
                      f"Cat(Fill(20, {inst_i}(31)), {inst_i}(7), {inst_i}(30,25), {inst_i}(11,8), 0.U(1.W)).asSInt")
    for name in ("fetch_page_fault", "fetch_access"):
        value = int(re.search("val " + name + r" = (0x[0-9a-f]+)", inst)[1], 0)
        src = src.replace(f"Causes.{name}.U", f"{value}.U")

    # Resolve the overloaded helper by arity.
    src = src.replace("def rotateLeft(in: UInt, n:", "def rotateLeftN(in: UInt, n:")
    for ptr in ("enq_ptr", "deq_ptr"):
        src = src.replace(f"rotateLeft({ptr},", f"rotateLeftN({ptr},")
    return src


def _annotations(width):
    targets = ["BundleBridgeNexus_UInt10", "BundleBridgeNexus_UInt32", "BundleBridgeNexus_NoOutput",
               "BundleBridgeNexus_TraceAux", "BundleBridgeNexus_NoOutput_1", "TLWidthWidget8",
               "TLWidthWidget8_1", "TLBuffer_a32d128s4k4z4c_1"]
    annotations = [{"class": "firrtl.passes.InlineAnnotation", "target": "ShuttleTile." + name}
                   for name in targets]
    fields = ["debug_tsc_reg", "debug_irt_reg"]
    for unit in ("ll_bypass", "wb_bypasses", "com_bypasses", "mem_bypasses", "ex_bypasses"):
        for lane in range(1 if unit == "ll_bypass" else width):
            fields.extend(f"{unit}_{lane}.{key}" for key in ("can_bypass", "data", "dst", "valid"))
    for lane in range(width):
        suffix = "" if lane == 0 else f"_{lane}"
        fields.extend(f"{key}_data_hazard{suffix}" for key in ("rs1", "rs2", "rd"))
        fields.append(f"rrd_stall_data[{lane}]")
    annotations.extend({"class": "firrtl.transforms.DontTouchAnnotation",
                        "target": "~ShuttleTile|ShuttleCore>" + field} for field in fields)
    return annotations


def _prepare(work, width):
    if width not in (2, 3):
        raise ValueError("Supported Shuttle retire widths are 2 and 3")
    design = work / "design"
    design.mkdir()
    for name in ("rocket-chip", "chisel"):
        (work / name).symlink_to(ROOT / ".tools/upstream" / name, target_is_directory=True)
    tree = source(*PIN)
    (work / "shuttle").symlink_to(tree, target_is_directory=True)
    (work / "FetchBuffer.scala").write_text(
        _fetch_buffer(tree / "src/main/scala", work / "rocket-chip/src/main/scala"))
    src = HERE / "src"
    for path in src.glob("*.nch"):
        if path.stem in ("ShuttleCore2", "ShuttleCore3", "ShuttleDCacheMSHR"):
            continue
        dst = design / path.name
        if path.stem in ("Bundles", "CSRFile", "ShuttleFrontend"):
            dst.write_text(path.read_text().replace("@retireWidth@", str(width)))
        else:
            dst.symlink_to(path)
    (design / "ShuttleCore.nch").symlink_to(src / f"ShuttleCore{width}.nch")
    mshr = (src / "ShuttleDCacheMSHR.nch").read_text()
    for index in range(4):
        name = "ShuttleDCacheMSHR" + (f"_Variant{index + 1}" if index else "")
        (design / (name + ".nch")).write_text(mshr.replace("@name@", name).replace(
            "@id@", str(index)).replace("@idWidth@", str(max(1, index.bit_length()))))
    (design / "annotations.json").write_text(json.dumps(_annotations(width)))
    return design


def build(kind: str, work: Path, out: Path, profile="fast") -> dict:
    width = {"shuttle": 2, "shuttle3": 3}[kind]
    work = work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    design = _prepare(work, width)
    events, report = work / "events.fcb", out / (kind + ".json")
    subprocess.run([TOOLS / "chisel", "--shuttle", work, design, str(width), report, events], check=True)
    subprocess.run([TOOLS / "direct", events, profile], cwd=work, check=True)
    files = (work / "filelist.f").read_text().splitlines()
    (out / "ShuttleTile.sv").write_text("\n".join((work / name).read_text() for name in files))
    return json.loads(report.read_text())["design"]["boundary"]
