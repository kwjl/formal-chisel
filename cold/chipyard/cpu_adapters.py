"""Data-only CPU descriptors, native CDE profiles and checked TileLink wiring."""

import json
import re
import shutil
import subprocess
from pathlib import Path

from sources import ROOT

HERE = Path(__file__).resolve().parent
CHECKER = ROOT / ".tools/cold/check-sv"
NOTICES = {"LICENSE.ibex", "LICENSE.wrapper", "CREDITS.md"}
CVA6_NOTICES = {
    "LICENSE." + name
    for name in (
        "Berkeley.cva6",
        "SiFive.cva6",
        "SiFive.riscv-dbg",
        "axi",
        "axi_riscv_atomics",
        "common_cells",
        "cva6",
        "fpga-support",
        "fpu",
        "fpu_div_sqrt_mvp",
        "riscv-dbg",
    )
}
COMMON = {
    "clock": 1,
    "reset": 1,
    "io_hartid": 10,
    "io_reset_vector": 32,
    "io_msip": 1,
    "io_mtip": 1,
    "io_meip": 1,
    "io_seip": 1,
}
IBEX = {"name": "Ibex", "top": "WordIbex", "isa": "rv32imc", "bootOffset": 128, "kind": "ibex", "pins": {}}
IBEX_TLC = dict(
    IBEX, name="IbexTLC", top="TLCIbex", kind="ibex-tlc", protocol="tlc", endSourceId=4, probeSource=1
)
LEGACY_CVA6 = {
    "name": "CVA6",
    "kind": "cva6",
    "top": "AxiCVA6",
    "isa": "rv64imafdc",
    "supervisor": True,
    "bootOffset": 0,
    "pins": {},
    "protocol": "axi4",
    "idBits": 4,
    "depth": 4,
}
CVA6 = dict(LEGACY_CVA6, top="CoherentCVA6", protocol="axi4wt")
AXI = ("axi4", "axi4wt")
PRESETS = {d["kind"]: d for d in (IBEX, IBEX_TLC, CVA6)}
BRIDGES = {"word": "NativeWordTL", **dict.fromkeys(AXI, "NativeAXI4TL")}
OPTIONS = {"word": {}, "tlc": {"endSourceId": 16, "probeSource": 0}, "axi4": {"idBits": 4, "depth": 4}}
OPTIONS["axi4wt"] = OPTIONS["axi4"]


def protocol(desc):
    # generator/1 archives made before the protocol field carry word masters.
    return desc.get("protocol", "word")


def geometry(desc):
    mode = protocol(desc)
    if mode == "word":
        return {"beatBytes": 16, "wordBytes": 4, "endSourceId": 1}
    return {
        "beatBytes": 16,
        "protocol": mode,
        "wordBytes": 8 if mode in AXI else 0,
        "endSourceId": desc["depth"] if mode in AXI else desc["endSourceId"],
        "probeSource": desc.get("probeSource", 0),
        "idBits": desc.get("idBits", 0),
    }


def mixin(desc, count):
    g = geometry(desc)
    args = f'"{desc["name"]}", {count}'
    if protocol(desc) != "word":
        args += f', "{g["protocol"]}", {g["endSourceId"]}, {g["probeSource"]}, {g["idBits"]}'
    return f"new WithNAdapterCores({args})"


def client(desc):
    if protocol(desc) == "tlc":
        return f":tlc:{desc['probeSource']}"
    if protocol(desc) in AXI:
        return f":{protocol(desc)}:{desc['idBits']}"
    return ":ul"


def check_edge(desc, edge):
    coherent = protocol(desc) == "tlc"
    g = geometry(desc)
    expected = dict(
        g,
        hasBCE=coherent,
        probeBytes=64 if coherent else 0,
        sourceBits=max(1, (g["endSourceId"] - 1).bit_length()),
    )
    if any(edge.get(k) != v for k, v in expected.items()):
        raise ValueError(f"incompatible CPU adapter edge for {desc['name']}")


def source_bits(desc):
    return max(1, (desc["endSourceId"] - 1).bit_length())


def interface(desc):
    """Return ordered canonical input and output widths, relative to the CPU."""
    mode = protocol(desc)
    if mode == "word":
        return (
            dict(COMMON, io_ready=1, io_rdata=32, io_error=1),
            {"io_valid": 1, "io_address": 32, "io_wdata": 32, "io_wmask": 4},
        )
    inputs, outputs = COMMON.copy(), {}
    if mode in AXI:
        if mode == "axi4wt":
            inputs.update(io_inv_valid=1, io_inv_address=32)
            outputs.update(io_inv_ready=1, io_axi_awatop=6)
        address = {"id": desc["idBits"], "addr": 64, "len": 8, "size": 3, "burst": 2, "lock": 1}
        payloads = {
            "ar": address,
            "aw": address,
            "w": {"data": 64, "strb": 8, "last": 1},
            "r": {"id": desc["idBits"], "data": 64, "resp": 2, "last": 1},
            "b": {"id": desc["idBits"], "resp": 2},
        }
        for channel, fields in payloads.items():
            send, recv = (outputs, inputs) if channel in ("ar", "aw", "w") else (inputs, outputs)
            prefix = "io_axi_" + channel
            recv[prefix + "ready"] = 1
            send[prefix + "valid"] = 1
            send.update({prefix + key: width for key, width in fields.items()})
    else:
        request = {
            "opcode": 3,
            "param": 3,
            "size": 4,
            "source": source_bits(desc),
            "address": 32,
            "mask": 16,
            "data": 128,
            "corrupt": 1,
        }
        release = {k: w for k, w in request.items() if k != "mask"}
        response = {
            "opcode": 3,
            "param": 2,
            "size": 4,
            "source": source_bits(desc),
            "sink": 4,
            "denied": 1,
            "data": 128,
            "corrupt": 1,
        }
        for channel, fields in {
            "a": request,
            "b": dict(request, param=2),
            "c": release,
            "d": response,
            "e": {"sink": 4},
        }.items():
            send, recv = (outputs, inputs) if channel in "ace" else (inputs, outputs)
            prefix = f"io_tl_{channel}_"
            recv[prefix + "ready"] = 1
            send[prefix + "valid"] = 1
            send.update({prefix + "bits_" + key: width for key, width in fields.items()})
    return inputs, outputs


def notices(desc):
    if desc["kind"] == "cva6":
        return CVA6_NOTICES
    return NOTICES if desc["kind"] in ("ibex", "ibex-tlc") else set()


def bridges(adapters):
    return {BRIDGES[protocol(d)] + ".sv" for d in adapters.values() if protocol(d) in BRIDGES}


def check_depth(depth):
    if type(depth) is not int or depth not in (2, 4, 8, 16):
        raise ValueError("AXI4 depth must be 2, 4, 8 or 16")


def validate(desc):
    if not isinstance(desc, dict) or not IBEX.keys() <= desc.keys():
        raise ValueError("invalid CPU metadata")
    mode = protocol(desc)
    options = set(desc) - IBEX.keys() - {"protocol", "supervisor"}
    if mode not in OPTIONS or options != OPTIONS[mode].keys():
        raise ValueError("invalid CPU protocol or options")
    if mode == "tlc":
        end, probe = desc["endSourceId"], desc["probeSource"]
        if type(end) is not int or type(probe) is not int or not 0 <= probe < end <= 16:
            raise ValueError("TL-C requires 0 <= probeSource < endSourceId <= 16")
    if mode in AXI:
        check_depth(desc["depth"])
        if type(desc["idBits"]) is not int or not 1 <= desc["idBits"] <= 8:
            raise ValueError("AXI4 idBits must be in [1, 8]")
    family, pins = desc["name"], desc["pins"]
    if (
        not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,62}", family)
        or family.lower()
        in {"largeboom", "bigrocket", "boom", "rocket", "mixed", "vexii", "boom3", "shuttle", "shuttle3"}
        or family.lower().startswith("sodor")
    ):
        raise ValueError(f"reserved or invalid CPU name {family!r}")
    for kind, preset in PRESETS.items():
        if desc == LEGACY_CVA6:
            continue
        if (desc["kind"] == kind or family.lower() == preset["name"].lower()) and desc != preset:
            raise ValueError(f"use the {kind} preset for {preset['name']}")
    if (
        desc["kind"] not in (*PRESETS, "rtl", "module")
        or not re.fullmatch(r"rv(32|64)im?a?(fd?)?c?", desc["isa"])
        or type(desc.get("supervisor", False)) is not bool
        or (desc.get("supervisor") and not desc["isa"].startswith("rv64"))
        or type(desc["bootOffset"]) is not int
        or desc["bootOffset"] not in (0, 128)
    ):
        raise ValueError("unsupported CPU type, ISA, supervisor or reset offset")
    inputs, outputs = interface(desc)
    ports = inputs | outputs
    if not isinstance(pins, dict) or pins.keys() - ports.keys():
        raise ValueError("unknown CPU pin")
    mapped = [pins.get(k, k) for k in ports]
    if any(not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]{0,126}", v) for v in [desc["top"], *mapped]) or len(
        set(mapped)
    ) != len(mapped):
        raise ValueError("invalid CPU module name or duplicate pin mapping")


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate CPU descriptor key")
    return obj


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
    files = {"adapters.json", *bridges(adapters)}
    for d in adapters.values():
        files.update({d["file"], *notices(d)})
    return files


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
    inputs, outputs = interface(desc)
    widths = inputs | outputs
    pins = {k: desc["pins"].get(k, k) for k in widths}
    if set(pins.values()) != set(actual):
        raise ValueError(f"incompatible CPU port set on {desc['top']}")
    canonical = {k: actual[v] for k, v in pins.items()}
    for key, pin in canonical.items():
        if pin != {"width": widths[key], "direction": "input" if key in inputs else "output"}:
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
    built = {}
    for i, path in enumerate(paths):
        unit = work / f"cpu-{i}.sv"
        if str(path) in PRESETS:
            desc = PRESETS[str(path)]
            if desc == CVA6:
                import cva6 as core

                wrapper = "CoherentCVA6.sv"
            else:
                import ibex as core

                wrapper = "WordIbex.sv"
            if core not in built:
                folder = work / f"preset-{i}"
                folder.mkdir()
                build = core.coherent_build if desc == CVA6 else core.build
                built[core] = folder / (build(folder) + ".sv")
            units = [built[core], HERE / wrapper]
            if desc == IBEX_TLC:
                units.append(HERE / "TLCIbex.sv")
            unit.write_bytes(b"\n".join(f.read_bytes() for f in units))
            for f in notices(desc):
                shutil.copyfile(built[core].parent / f, work / f)
        else:
            obj = json.loads(path.read_text(), object_pairs_hook=unique)
            if not isinstance(obj, dict):
                raise ValueError("expected a CPU descriptor")
            if not isinstance(obj.get("protocol", "word"), str):
                raise ValueError("CPU protocol must be a string")
            mode = obj.get("protocol", "word").lower()
            mode = {"tilelink-c": "tlc", "tl-c": "tlc"}.get(mode, mode)
            if mode not in OPTIONS:
                raise ValueError("unknown CPU protocol")
            if set(obj) - {
                "name",
                "top",
                "isa",
                "bootOffset",
                "pins",
                "rtl",
                "generator",
                "protocol",
                "supervisor",
                *OPTIONS[mode],
            } or ("generator" in obj) == ("rtl" in obj):
                raise ValueError("CPU descriptor requires either generator or ordered rtl files")
            desc = {
                "name": obj["name"],
                "isa": obj["isa"],
                "top": obj["top"],
                "bootOffset": obj.get("bootOffset", 0),
                "pins": obj.get("pins", {}),
                "kind": "module" if "generator" in obj else "rtl",
            }
            desc.update(protocol=mode, supervisor=obj.get("supervisor", False))
            desc.update({k: obj.get(k, v) for k, v in OPTIONS[mode].items()})
            validate(desc)
            if "generator" in obj:
                child = work / f"module-{i}"
                child.mkdir()
                module = asset(path, obj["generator"])
                if module.resolve() == output.resolve():
                    raise ValueError("CPU generator input and system output must be different")
                meta = read_generator(module, child)
                image = child / "module.ir"
                if (
                    not image.is_file()
                    or meta["top"] != desc["top"]
                    or signature(image)["top"] != desc["top"]
                ):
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
    for filename in bridges(registry(raw)):
        shutil.copyfile(HERE / filename, work / filename)
    return members(raw)


def materialize(product, out, lower, contents):
    """Bind each selected adapter family once, independent of its hart count."""
    if not product.adapters:
        return []
    files = []
    for family, desc in product.adapters.items():
        # The coherent preset wraps the exact same WordIbex definition.
        if family == "Ibex" and "IbexTLC" in product.adapters:
            continue
        src = product.assets / desc["file"]
        dest = out / src.with_suffix(".sv").name
        if desc["kind"] == "module":
            directory = product.assets / src.stem
            directory.mkdir()
            lower(product.assets, src, directory, product.parameters.get(family, {}),
                  product.backend, "adapter_" + family, desc["top"])
            dest.write_text(contents(directory))
        else:
            if desc["kind"] == "cva6":
                import cva6

                cva6.specialize(src, dest, product.memory, protocol(desc) == "axi4wt" or len(product.tiles) == 1)
            else:
                shutil.copyfile(src, dest)
            for f in notices(desc):
                shutil.copyfile(product.assets / f, out / f)
        files.append(dest.name)
    return files


def route(desc, ports, bridge, manager, sv):
    """Only for legacy blocking wrappers without a NativeFabric instance."""

    def bindings(body):
        pairs = re.findall(r"\.(\w+)\(([^)]+)\)", body)
        if len(dict(pairs)) != len(pairs):
            raise ValueError("duplicate CPU connection")
        return dict(pairs)

    mode = protocol(desc)
    inputs, outputs = interface(desc)
    physical = bindings(ports)
    pins = {p: physical.get(desc["pins"].get(p, p)) for p in inputs | outputs}
    hart = re.fullmatch(r"10'd(\d+)", pins["io_hartid"] or "")
    if mode == "tlc":
        if bridge:
            raise ValueError("unexpected bridge on a coherent CPU")
        bus = {p.replace("io_tl_", "auto_buffer_out_"): net for p, net in pins.items()}
    else:
        expected = BRIDGES[mode]
        if mode in AXI:
            expected += f" #(.ID_BITS({desc['idBits']}), .DEPTH({desc['depth']}))"
        if mode == "axi4wt":
            expected = expected[:-1] + ", .WT(1))"
        if not bridge or bridge[0] != expected:
            raise ValueError("incorrect CPU bridge or parameters")
        bus = bindings(bridge[1])
    lane = re.fullmatch(r"auto_buffer_out_a_valid\[(\d+)\]", bus.get("auto_buffer_out_a_valid") or "")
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
    if mode != "tlc":
        widths = inputs | outputs
        if mode == "axi4wt" and (bus.get("atomic") != f"cpu_atomic[{slot}]" or
                                bus.get("exclusive_ok") != f"cpu_exokay[{slot}]"):
            raise ValueError("incorrect CPU atomic connection")
        for p in pins.keys() - COMMON.keys():
            if p.startswith("io_inv_"):
                if pins[p] != f"{p[3:]}[{slot}]":
                    raise ValueError("incorrect CPU invalidation connection")
                continue
            if (
                pins[p] != f"{mode}_{i}_{p}"
                or pins[p] != bus.get(p)
                or f"wire [{widths[p] - 1}:0] {pins[p]};" not in sv
            ):
                raise ValueError(f"incorrect CPU adapter wiring for {p}")
    for direction, _, p in manager:
        net = f"{p}[{slot}]"
        if mode == "tlc" and p.endswith("_source") and source_bits(desc) < 4:
            width = source_bits(desc)
            if direction == "input" and f"assign {net}[3:{width}] = '0;" not in sv:
                raise ValueError(f"incorrect CPU TileLink source extension {p}")
            net += f"[{width - 1}:0]"
        if mode == "tlc" or p.startswith(("auto_buffer_out_a_", "auto_buffer_out_d_")):
            if bus.get(p) != net:
                raise ValueError(f"incorrect CPU TileLink connection {p}")
        elif direction == "input" and f"assign {net} = '0;" not in sv:
            raise ValueError(f"missing inactive CPU channel tie-off {p}")
    return i, slot


def proof(out, adapters, routes, edges, sv):
    """Bind linked Moore port shapes and negotiated client properties to each product."""
    files = (out / "filelist.f").read_text().splitlines()
    actual = ports(out, "NativeSystem", files, [d["top"] for d in adapters.values()])
    report, shapes, expected = {}, [], []
    for family, desc in adapters.items():
        pins = contract(desc, actual[desc["top"]])
        report[family] = pins
        inputs, outputs = interface(desc)
        shapes.append([(v["width"], int(v["direction"] == "output")) for v in pins.values()])
        expected.append([(w, int(k in outputs)) for k, w in (inputs | outputs).items()])
    (out / "cpu-ports.json").write_text(json.dumps(report, indent=2) + "\n")
    words, caches, masters = [], [], []
    if sv is None:
        # NativeFabric checks each elaborated nibble in Wiring.lean.
        packed = sum(e.get("probeSource", 0) << (4 * e["sinkPort"]) for e in edges)
    else:
        probes = re.findall(r"\.PROBE_SOURCES\(\d+'h([0-9a-f]+)\)", sv)
        packed = int(probes[0], 16) if probes else 0
    for e in edges:
        if e.get("protocol") == "tlc":
            caches.append(
                (
                    e["sinkPort"],
                    e["probeSource"],
                    e["endSourceId"],
                    e["sourceBits"],
                    e["probeBytes"],
                    e["beatBytes"],
                )
            )
        elif e.get("protocol") in AXI:
            masters.append(
                (
                    e["endSourceId"],
                    e["sourceBits"],
                    e["idBits"],
                    e["wordBytes"],
                    e["beatBytes"],
                    e["probeBytes"],
                )
            )
        else:
            words.append((e["wordBytes"], e["beatBytes"], e["endSourceId"], e["probeBytes"]))
    return f"""
namespace CPUAdapters
-- Pairs of (bits, output flag) in canonical CPU pin order.
def expected : List (List (Nat × Nat)) := {expected}
def interfaces : List (List (Nat × Nat)) := {shapes}
theorem port_contract : interfaces = expected := by decide
def connected : List (Nat × Nat) := {routes}
theorem bridge_slots :
    connected.all (fun link => decide (slots[link.1]? = some link.2)) = true := by decide
def clients : List (Nat × Nat × Nat × Nat) := {words}
theorem word_clients : clients.all (fun e => decide (e = (4,16,1,0))) = true := by decide

def caches : List (Nat × Nat × Nat × Nat × Nat × Nat) := {caches}
theorem coherent_clients : caches.all (fun (slot, probe, limit, bits, block, beat) =>
    decide (({packed} / 16^slot) % 16 = probe ∧ probe < limit ∧ limit ≤ 2^bits ∧
            1 ≤ bits ∧ bits ≤ 4 ∧ block = 64 ∧ block = 4 * beat)) = true := by decide

def masters : List (Nat × Nat × Nat × Nat × Nat × Nat) := {masters}
theorem axi_clients : masters.all (fun (depth, bits, ids, word, beat, probe) =>
    decide (depth = 2^bits ∧ 1 ≤ bits ∧ bits ≤ 4 ∧ 1 ≤ ids ∧ ids ≤ 8 ∧
            word = 8 ∧ beat = 2 * word ∧ probe = 0)) = true := by decide

-- Distinct outstanding entries remain distinct on the manager source bus.
theorem source_tags {{depth : Nat}} (bound : depth ≤ 16) (i j : Fin depth) (h : i ≠ j) :
    BitVec.ofNat 4 i.val ≠ BitVec.ofNat 4 j.val :=
  HartId.distinct (w := 4) bound i j h

-- Response rings reserve a position before issue and retire from the head.
-- When below capacity the tail never overwrites an outstanding beat,
-- including when the reservation wraps past the last physical slot.
def ringSlot (depth head offset : Nat) :=
  if head + offset < depth then head + offset else head + offset - depth

theorem fresh_response_slot (depth head used older : Nat) (head_ok : head < depth)
    (credit : used < depth) (live : older < used) :
    ringSlot depth head used < depth ∧
    ringSlot depth head used ≠ ringSlot depth head older := by
  unfold ringSlot
  split <;> split <;> omega

-- Four 16-byte sectors exactly cover a line. Adjacent writebacks cannot
-- change a different line, even for the final block of the address space.
theorem line_sectors (line : Fin (2^26)) (beat : Fin 4) (byte : Fin 16) :
    let address := 64 * line.val + 16 * beat.val + byte.val
    address < 2^32 ∧ address / 64 = line.val ∧
      address % 64 / 16 = beat.val ∧ address % 16 = byte.val := by
  dsimp
  omega

-- Recover either 64-bit half's byte enables from the 128-bit beat.
theorem axi_strobes (lane : Fin 2) (mask : Fin 256) :
    let shift := 256 ^ lane.val
    mask.val * shift < 2^16 ∧ (mask.val * shift) / shift = mask.val ∧
      (mask.val * shift) % shift = 0 := by
  have h : lane.val = 0 ∨ lane.val = 1 := by omega
  rcases h with h | h <;> simp [h] <;> omega

theorem lane_strobes (lane : Fin 4) (mask : Fin 16) :
    let shift := 16 ^ lane.val
    mask.val * shift < 2^16 ∧ (mask.val * shift) / shift = mask.val ∧
      (mask.val * shift) % shift = 0 := by
  revert lane mask
  decide
end CPUAdapters
"""
