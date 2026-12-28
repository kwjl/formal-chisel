"""Bundle and link blocking CPU masters. Descriptors are data, never plug-ins."""

import json
import re
import shutil
import subprocess
from pathlib import Path

from sources import ROOT

HERE = Path(__file__).resolve().parent
CHECKER = ROOT / ".tools/cold/check-sv"
NOTICES = {"LICENSE.ibex", "LICENSE.wrapper", "CREDITS.md"}
# Ordered, canonical ABI. Direction is relative to the CPU.
INPUTS = {
    "clock": 1,
    "reset": 1,
    "io_hartid": 10,
    "io_reset_vector": 32,
    "io_msip": 1,
    "io_mtip": 1,
    "io_meip": 1,
    "io_seip": 1,
    "io_ready": 1,
    "io_rdata": 32,
    "io_error": 1,
}
OUTPUTS = {"io_valid": 1, "io_address": 32, "io_wdata": 32, "io_wmask": 4}
PORTS = INPUTS | OUTPUTS
MEMORY = {
    k: PORTS[k] for k in ("io_valid", "io_address", "io_wdata", "io_wmask", "io_ready", "io_rdata", "io_error")
}
IBEX = {"name": "Ibex", "top": "WordIbex", "isa": "rv32imc", "bootOffset": 128, "kind": "ibex", "pins": {}}


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate CPU descriptor key")
    return obj


def validate(desc):
    if not isinstance(desc, dict) or set(desc) != set(IBEX):
        raise ValueError("invalid CPU metadata")
    family, pins = desc["name"], desc["pins"]
    if (
        not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,62}", family)
        or family.lower()
        in {
            "largeboom",
            "bigrocket",
            "boom",
            "rocket",
            "mixed",
            "cva6",
            "vexii",
            "boom3",
            "shuttle",
            "shuttle3",
        }
        or family.lower().startswith("sodor")
    ):
        raise ValueError(f"reserved or invalid CPU name {family!r}")
    if (desc["kind"] == "ibex" or family.lower() == "ibex") and desc != IBEX:
        raise ValueError("use the ibex preset for Ibex")
    if (
        desc["kind"] not in ("ibex", "rtl", "module")
        or not re.fullmatch(r"rv(32|64)im?c?", desc["isa"])
        or type(desc["bootOffset"]) is not int
        or desc["bootOffset"] not in (0, 128)
    ):
        raise ValueError("unsupported CPU type, ISA or reset offset")
    if not isinstance(pins, dict) or pins.keys() - PORTS.keys():
        raise ValueError("unknown CPU pin")
    mapped = [pins.get(k, k) for k in PORTS]
    if any(not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]{0,126}", v) for v in [desc["top"], *mapped]) or len(
        set(mapped)
    ) != len(mapped):
        raise ValueError("invalid CPU module name or duplicate pin mapping")


def registry(raw):
    data = json.loads(raw, object_pairs_hook=unique)
    if not isinstance(data, list) or not 1 <= len(data) <= 64:
        raise ValueError("expected 1 to 64 CPU adapter descriptors")
    by_name = {}
    tops = set()
    for i, desc in enumerate(data):
        validate(desc)
        if desc["name"] in by_name or desc["top"] in tops:
            raise ValueError("duplicate CPU adapter name or module")
        tops.add(desc["top"])
        suffix = "ir" if desc["kind"] == "module" else "sv"
        by_name[desc["name"]] = dict(desc, file=f"cpu-{i}.{suffix}")
    return by_name


def members(raw):
    adapters = registry(raw)
    files = {"adapters.json", "NativeWordTL.sv", *(d["file"] for d in adapters.values())}
    return files | NOTICES if "Ibex" in adapters else files


def available(assets):
    path = assets / "adapters.json"
    return registry(path.read_bytes()) if path.exists() else {}


def ports(directory, top, files, names):
    if not CHECKER.is_file():
        raise ValueError("CPU adapters require the native CIRCT check-sv tool with Moore support")
    return json.loads(
        subprocess.check_output([CHECKER, "--ports-of", ",".join(names), top, *files], cwd=directory)
    )


def contract(desc, actual):
    pins = {k: desc["pins"].get(k, k) for k in PORTS}
    if set(pins.values()) != set(actual):
        raise ValueError(f"incompatible CPU port set on {desc['top']}")
    canonical = {k: actual[v] for k, v in pins.items()}
    for key, pin in canonical.items():
        if pin != {"width": PORTS[key], "direction": "input" if key in INPUTS else "output"}:
            raise ValueError(f"incompatible CPU port {key} on {desc['top']}")
    return canonical


def asset(path, filename):
    # All descriptor references are local to its directory. The private
    # runner also checks confinement relative to its approved workspace.
    ref = Path(filename)
    if ref.is_absolute() or not ref.parts or ".." in ref.parts:
        raise ValueError("expected a relative CPU input path")
    src = path.parent
    for part in ref.parts:
        src = src / part
        if src.is_symlink():
            raise ValueError("symlink in CPU input")
    if not src.is_file():
        raise ValueError(f"missing CPU input {src}")
    return src


def bundle(work, paths, output, read_generator, signature):
    if len(paths) > 64:
        raise ValueError("expected at most 64 CPU adapter descriptors")
    entries = []
    for i, path in enumerate(paths):
        unit = work / f"cpu-{i}.sv"
        if str(path) == "ibex":
            import ibex

            folder = work / f"ibex-{i}"
            folder.mkdir()
            top = ibex.build(folder)
            unit.write_bytes(
                (folder / (top + ".sv")).read_bytes() + b"\n" + (HERE / "WordIbex.sv").read_bytes()
            )
            for f in NOTICES:
                shutil.copyfile(folder / f, work / f)
            desc = IBEX
        else:
            obj = json.loads(path.read_text(), object_pairs_hook=unique)
            if (
                not isinstance(obj, dict)
                or set(obj) - {"name", "top", "isa", "bootOffset", "pins", "rtl", "generator"}
                or ("generator" in obj) == ("rtl" in obj)
            ):
                raise ValueError("CPU descriptor requires either generator or ordered rtl files")
            desc = {
                "name": obj["name"],
                "isa": obj["isa"],
                "top": obj["top"],
                "bootOffset": obj.get("bootOffset", 0),
                "pins": obj.get("pins", {}),
                "kind": "module" if "generator" in obj else "rtl",
            }
            validate(desc)
            if "generator" in obj:
                child = work / f"module-{i}"
                child.mkdir()
                module = asset(path, obj["generator"])
                if module.resolve() == output.resolve():
                    raise ValueError("CPU generator input and system output must be different")
                meta = read_generator(module, child)
                image = child / "module.ir"
                if not image.is_file() or meta["top"] != desc["top"] or signature(image)["top"] != desc["top"]:
                    raise ValueError("CPU generator must be a matching standalone module")
                image.rename(unit.with_suffix(".ir"))
            else:
                if not isinstance(obj["rtl"], list) or not obj["rtl"]:
                    raise ValueError("expected an ordered non-empty CPU file list")
                files = [asset(path, f) for f in obj["rtl"]]
                if len(set(files)) != len(files) or any(f.suffix not in (".v", ".sv") for f in files):
                    raise ValueError("expected distinct Verilog or SystemVerilog files")
                unit.write_bytes(b"\n".join(f.read_bytes() for f in files) + b"\n")
        if desc["kind"] != "module":
            # Require self-contained units. Includes would reintroduce input
            # dependencies at product time and could escape a private workspace.
            if re.search(rb"`include\b", unit.read_bytes()):
                raise ValueError("expand includes before bundling CPU RTL")
            top = desc["top"]
            contract(desc, ports(work, top, [unit.name], [top])[top])
        entries.append(desc)
    raw = json.dumps(entries, sort_keys=True).encode()
    (work / "adapters.json").write_bytes(raw)
    shutil.copyfile(HERE / "NativeWordTL.sv", work / "NativeWordTL.sv")
    return members(raw)


def materialize(product, out, lower, contents):
    """Bind each selected adapter family once, independent of its hart count."""
    if not product.adapters:
        return []
    files = []
    for family, desc in product.adapters.items():
        src = product.assets / desc["file"]
        dest = out / src.with_suffix(".sv").name
        if desc["kind"] == "module":
            directory = product.assets / src.stem
            directory.mkdir()
            lower(product.assets, src, directory, product.parameters.get(family, {}))
            dest.write_text(contents(directory))
        else:
            shutil.copyfile(src, dest)
            if desc["kind"] == "ibex":
                for f in NOTICES:
                    shutil.copyfile(product.assets / f, out / f)
        files.append(dest.name)
    return files


def route(desc, ports, bridge, manager, sv):
    """Read back the emitted wires independently of the instance renderer."""

    def bindings(body):
        return dict(re.findall(r"\.(\w+)\(([^)]+)\)", body))

    physical = bindings(ports)
    pins = {p: physical.get(desc["pins"].get(p, p)) for p in PORTS}
    bus = bindings(bridge)
    hart = re.fullmatch(r"10'd(\d+)", pins["io_hartid"] or "")
    lane = re.fullmatch(r"auto_buffer_out_a_valid\[(\d+)\]", bus.get("auto_buffer_out_a_valid", ""))
    if not hart or not lane:
        raise ValueError("missing CPU adapter wiring")
    i, slot = int(hart[1]), int(lane[1])
    for p in ("clock", "reset"):
        if pins[p] != p or bus.get(p) != p:
            raise ValueError("incorrect CPU clock or reset")
    if pins["io_reset_vector"] != "32'h10000" or any(
        pins["io_" + irq] != f"{irq}[{i}]" for irq in ("msip", "mtip", "meip", "seip")
    ):
        raise ValueError("incorrect CPU entry or interrupt wiring")
    for p in MEMORY:
        if pins[p] != f"word_{i}_{p}" or pins[p] != bus.get(p):
            raise ValueError(f"incorrect CPU adapter wiring for {p}")
    for direction, _, p in manager:
        net = f"{p}[{slot}]"
        if p.startswith(("auto_buffer_out_a_", "auto_buffer_out_d_")):
            if bus.get(p) != net:
                raise ValueError(f"incorrect CPU TileLink connection {p}")
        elif direction == "input" and f"assign {net} = '0;" not in sv:
            raise ValueError(f"missing inactive CPU channel tie-off {p}")
    return i, slot


def proof(out, adapters, routes, edges):
    """Extract linked Moore ports. Prove shape and word-lane bounds in Lean."""
    files = (out / "filelist.f").read_text().splitlines()
    actual = ports(out, "NativeSystem", files, [d["top"] for d in adapters.values()])
    report, shapes = {}, []
    for family, desc in adapters.items():
        pins = contract(desc, actual[desc["top"]])
        report[family] = pins
        shapes.append([(v["width"], int(v["direction"] == "output")) for v in pins.values()])
    (out / "cpu-ports.json").write_text(json.dumps(report, indent=2) + "\n")
    expected = [(width, int(pin in OUTPUTS)) for pin, width in PORTS.items()]
    profiles = [(e["wordBytes"], e["beatBytes"], e["endSourceId"], e["probeBytes"]) for e in edges]
    return f"""
namespace CPUAdapters
-- (bits, output flag) in canonical CPU pin order from the linked Moore IR.
def expected : List (Nat × Nat) := {expected}
def interfaces : List (List (Nat × Nat)) := {shapes}
theorem port_contract : interfaces.all (fun ports => decide (ports = expected)) = true := by decide
def connected : List (Nat × Nat) := {routes}
theorem bridge_slots :
    connected.all (fun link => decide (slots[link.1]? = some link.2)) = true := by decide
def clients : List (Nat × Nat × Nat × Nat) := {profiles}
theorem word_clients : clients.all (fun e => decide (e = (4,16,1,0))) = true := by decide

-- A four-bit byte-enable field placed in any word lane of a 16-byte beat
-- stays inside that lane and can be recovered without losing a strobe.
theorem lane_strobes (lane : Fin 4) (mask : Fin 16) :
    let shift := 16 ^ lane.val
    mask.val * shift < 2^16 ∧ (mask.val * shift) / shift = mask.val ∧
      (mask.val * shift) % shift = 0 := by
  revert lane mask
  decide
end CPUAdapters
"""
