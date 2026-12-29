"""Native elaboration for the two scalar WithNShuttleCores configurations."""

import hashlib
import json
import subprocess
from pathlib import Path

from sources import ROOT, external_root, source

HERE = Path(__file__).resolve().parent
TOOLS = ROOT / ".tools/cold"
PIN = next(line.split() for line in (HERE.parent / "system.lock").read_text().splitlines()
           if line.startswith("shuttle "))


def ports():
    base = external_root()
    for line in (HERE / "ports.lock").read_text().splitlines():
        digest, relative = line.split()
        path = base / relative
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Missing or modified external Shuttle port: {path}")
    return base / "shuttle"


def compiler():
    path = ROOT / ".tools/private/shuttle/chisel"
    if not path.is_file():
        raise ValueError("Run cold/native/build.sh --with-shuttle first")
    return path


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
    for name in ("rocket-chip", "chisel", "hardfloat"):
        (work / name).symlink_to(ROOT / ".tools/upstream" / name, target_is_directory=True)
    tree = source(*PIN)
    (work / "shuttle").symlink_to(tree, target_is_directory=True)
    src = ports() / "src"
    for path in (src / name for name in ("Bundles.nch", "Main.nch", "ShuttleDCache.nch")):
        dst = design / path.name
        if path.stem == "Bundles":
            dst.write_text(path.read_text().replace("@retireWidth@", str(width)))
        else:
            dst.symlink_to(path)
    (design / "ShuttleCore.nch").symlink_to(src / f"ShuttleCore{width}.nch")
    (design / "annotations.json").write_text(json.dumps(_annotations(width)))
    return design


def build(kind: str, work: Path, out: Path, profile="fast") -> dict:
    width = {"shuttle": 2, "shuttle3": 3}[kind]
    work = work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    design = _prepare(work, width)
    events, report = work / "events.fcb", out / (kind + ".json")
    subprocess.run([compiler(), "--shuttle", work, design, str(width), report, events], check=True)
    subprocess.run([TOOLS / "direct", events, profile], cwd=work, check=True)
    files = (work / "filelist.f").read_text().splitlines()
    (out / "ShuttleTile.sv").write_text("\n".join((work / name).read_text() for name in files))
    return json.loads(report.read_text())["design"]["boundary"]
