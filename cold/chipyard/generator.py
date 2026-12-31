"""Compile, inspect and elaborate data-only Chisel generator archives.

The Rust front end decodes the user's JSON or YAML. A fresh native process
loads each generator image. No host-language code is deserialized or imported
from a generator, and the archive never contains a product's event stream.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import cpu_adapters as cpu
import licensing
import native_system as system
from build import lean, publish
from sources import ROOT

CHISEL = system.TOOLS / "chisel"
DIRECT = system.TOOLS / "direct"
BACKENDS = ("fast", "release", "hw", "hw-only", "hw-synth", "auto")
OLD_FORMAT = "formal-chisel/generator/1"
FORMAT = "formal-chisel/generator/2"
SYSTEM = "ChipyardSystem"
MODULE_FILES = {"module.ir"}
CONCURRENT = {"NativeFabric.sv", "NativeMemory.sv", "NativeResponses.sv"}
SYSTEM_FILES = {"upstream.ir", "NativePlatform.ir", "NativeDevices.sv"}
LEGACY = {"NativeAXI.ir", "NativeCoherence.sv"}
# Rightmost attachments acquire the lowest hart IDs in these CDE mixins.
FAMILIES = {"LargeBoom": ("WithNLargeBooms", "BoomTileAttachParams", "boom"),
            "BigRocket": ("WithNBigCores", "RocketTileAttachParams", "rocket")}
PREFIX = ("new Config((site, here, up) => { case NativeMemoryTransactions => %d case MaxHartIdBits => 10 "
          "case SystemBusKey => up(SystemBusKey, site).copy(beatBytes = 16) }) ++ ")
SUFFIX = " ++ new WithoutTLMonitors ++ new BaseSubsystemConfig"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dump(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def fields(obj, keys, where):
    if not isinstance(obj, dict):
        raise ValueError(f"{where} must be a mapping")
    if extra := sorted(obj.keys() - set(keys)):
        raise ValueError(f"unsupported {where} field(s) {', '.join(extra)}")
    return obj


def name(text):
    if not isinstance(text, str) or not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]{0,126}", text):
        raise ValueError(f"expected a simple name, got {text!r}")
    return text


def integer(value, lo, hi, what):
    if type(value) is not int or not lo <= value <= hi:
        raise ValueError(f"{what} must be an integer in [{lo}, {hi}]")
    return value


def capacity(value, lo, hi, what):
    if isinstance(value, str):
        m = re.fullmatch(r"([1-9][0-9]{0,9})\s*(B|KiB|MiB|GiB)", value)
        if not m:
            raise ValueError(f"invalid {what} size {value!r}")
        value = int(m[1]) << {"B": 0, "KiB": 10, "MiB": 20, "GiB": 30}[m[2]]
    integer(value, lo, hi, what)
    if value & (value - 1):
        raise ValueError(f"{what} must be a power of two in bytes")
    return value


def compile_system(work, sources, fabric):
    if len(sources) != 1 or not sources[0].is_dir():
        raise ValueError("ChipyardSystem expects one upstream root, e.g. .tools/upstream")
    root = sources[0]
    if (root / "generators").is_dir():
        root = root / "generators"
    extra = {"Fabric.scala": fabric or system.HERE / "Fabric.scala",
             "large.json": ROOT / "cold/meta/large.json"}
    # Chipyard may get Chisel from a source JAR. Only the small pinned
    # utility source set from prepare.py is required in that case.
    chisel = "chisel/src/chisel3"
    if not (root / chisel).is_dir():
        extra[chisel] = system.UPSTREAM / chisel
    if not (root / "hardfloat").is_dir():
        candidates = [root / "berkeley-hardfloat", root / "rocket-chip/hardfloat"]
        hardfloat = next((f for f in candidates if (f / "hardfloat/src/main/scala").is_dir()), None)
        if hardfloat:
            view = work / "generators"
            view.mkdir()
            for k in ("boom", "rocket-chip", "chisel", "hardfloat"):
                src = hardfloat if k == "hardfloat" else root / k
                if src.is_dir():
                    (view / k).symlink_to(src.resolve(), target_is_directory=True)
            root = view
    # Adapt the two pinned Scala reference harnesses once at compile time.
    # Keep the LazyModule topology, replace the 64-hart precondition with
    # a constructor argument, and omit the JVM launcher and Config value.
    for kind, (entry, _) in system.TILES.items():
        src = entry.read_text().split("\nobject ", 1)[0]
        for old, new in (("class Boundary(", "class Boundary(hartCount: Int)("),
                         ("tiles.size == 64", "tiles.size == hartCount"),
                         ("0 until 64", "0 until hartCount")):
            if src.count(old) != 1:
                raise ValueError(f"unrecognized boundary in {entry}")
            src = src.replace(old, new)
        path = work / (kind + ".scala")
        path.write_text(src)
        extra[path.name] = path
    files = [item for pair in extra.items() for item in pair]
    subprocess.run([CHISEL, "--compile-library", root, work / "upstream.ir", *files], check=True)
    subprocess.run([CHISEL, "--compile-module", work / "NativePlatform.ir", "NativePlatform",
                    system.HERE / "NativePlatform.scala"], check=True)
    # Archive only parameterized primitives and compiled generator code.
    for file in ("NativeDevices.sv", *CONCURRENT):
        shutil.copyfile(system.HERE / file, work / file)


def compile_generator(sources, top, output, fabric=None, peripheral=None, cpu_adapters=()):
    name(top)
    if output.suffix != ".fcgen" or output.is_symlink():
        raise ValueError("output must be a .fcgen file")
    folder = output.absolute().parent
    folder.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=folder) as tmp:
        work = Path(tmp)
        if top == SYSTEM:
            compile_system(work, sources, fabric)
            members = SYSTEM_FILES | CONCURRENT
            if cpu_adapters:
                members = members | cpu.bundle(work, cpu_adapters, output, read_generator, signature)
            if peripheral:
                if peripheral.resolve() == output.resolve():
                    raise ValueError("peripheral input and output must be different")
                child = work / "child"
                child.mkdir()
                if read_generator(peripheral, child)["top"] == SYSTEM:
                    raise ValueError("expected a module generator for --peripheral")
                (child / "module.ir").rename(work / "peripheral.ir")
                members = members | {"peripheral.ir"}
        else:
            if fabric or peripheral or cpu_adapters:
                raise ValueError("--fabric, --peripheral and --cpu-adapter require ChipyardSystem")
            files = []
            for src in sources:
                if src.is_dir():
                    files.extend(sorted(src.rglob("*.scala")))
                elif src.is_file() and src.suffix == ".scala":
                    files.append(src)
                else:
                    raise ValueError(f"expected Scala file or source tree, got {src}")
            if not files or len(set(f.resolve() for f in files)) != len(files):
                raise ValueError("expected a non-empty collection of distinct Scala files")
            subprocess.run([CHISEL, "--compile-module", work / "module.ir", top, *files], check=True)
            members = MODULE_FILES
        payload = {key: (work / key).read_bytes() for key in sorted(members)}
        presets = {str(a).split("-")[0] for a in cpu_adapters if str(a) in cpu.PRESETS}
        children = sorted(work.glob("module-*/" + licensing.BUNDLE))
        if peripheral:
            children.append(work / "child" / licensing.BUNDLE)
        payload[licensing.BUNDLE] = licensing.bundle(
            presets, (p.read_bytes() for p in children if p.is_file()), licensing.supplied())
        meta = {"format": FORMAT, "top": top, "sha256": {k: sha(v) for k, v in payload.items()}}
        tmpfile = work / "archive"
        with zipfile.ZipFile(tmpfile, "w") as archive:
            # ZipInfo fixes the timestamp, so paths and mtimes do not affect output.
            archive.writestr(zipfile.ZipInfo("generator.json"), json.dumps(meta, sort_keys=True))
            for key, data in payload.items():
                archive.writestr(zipfile.ZipInfo(key), data)
        if output.exists():
            read_generator(output)
        os.replace(tmpfile, output)


def read_generator(path, assets=None):
    with zipfile.ZipFile(path) as archive:
        keys = archive.namelist()
        if (len(keys) != len(set(keys)) or "generator.json" not in keys or
                any(f.compress_type != zipfile.ZIP_STORED or f.file_size > 256 << 20
                    for f in archive.infolist()) or archive.getinfo("generator.json").file_size > 65536):
            raise ValueError("invalid generator archive")
        meta = json.loads(archive.read("generator.json"))
        top = name(meta["top"])
        expected = SYSTEM_FILES if top == SYSTEM else MODULE_FILES
        if top == SYSTEM:
            expected = expected | (CONCURRENT if "NativeFabric.sv" in keys else LEGACY)
        if top == SYSTEM and "adapters.json" in keys:
            if archive.getinfo("adapters.json").file_size > 1 << 20:
                raise ValueError("oversized adapter metadata")
            expected = expected | cpu.members(archive.read("adapters.json"))
        if top == SYSTEM and "peripheral.ir" in keys:
            expected = expected | {"peripheral.ir"}
        if meta["format"] == FORMAT:
            expected = expected | {licensing.BUNDLE}
            if licensing.BUNDLE in keys and not 0 < archive.getinfo(licensing.BUNDLE).file_size <= licensing.LIMIT:
                raise ValueError("invalid license bundle size")
        if (meta["format"] not in (FORMAT, OLD_FORMAT) or set(keys) != expected | {"generator.json"} or
                set(meta["sha256"]) != expected):
            raise ValueError("unsupported generator version or member list")
        for key in expected:
            data = archive.read(key)
            if sha(data) != meta["sha256"][key]:
                raise ValueError(f"generator checksum mismatch for {key}")
            if assets:
                (assets / key).write_bytes(data)
    return meta


def inspect_generator(path):
    with tempfile.TemporaryDirectory() as tmp:
        assets = Path(tmp)
        info = read_generator(path, assets)
        if info["top"] == SYSTEM:
            info["interface"] = {
                "generators": {name: desc[0] for name, desc in FAMILIES.items()},
                "harts": [1, 64], "RAM": ["1MiB", "1GiB"], "sharedCache": ["256B", "64KiB"],
                "interconnect": "TileLink", "top": "NativeSystem",
            }
            if (assets / "peripheral.ir").exists():
                info["interface"]["peripheral"] = signature(assets / "peripheral.ir")
            for family, desc in cpu.available(assets).items():
                info["interface"]["generators"][family] = "WithNAdapterCores"
                if desc["kind"] == "module":
                    desc["interface"] = signature(assets / desc["file"])
                info["interface"].setdefault("adapters", {})[family] = desc
        else:
            interface = signature(assets / "module.ir")
            if interface["top"] != info["top"]:
                raise ValueError("inconsistent module name in archive")
            info["interface"] = interface
    return info


def signature(image):
    return json.loads(subprocess.check_output([CHISEL, "--inspect-module", image]))


def system_expression(spec, adapters, transactions):
    """Interpret the two equivalent spellings of a product's CDE mixin chain."""
    if ("cores" in spec) == ("config" in spec):
        raise ValueError("specify exactly one of system.cores and system.config")
    chain, count = [], 0
    if "config" in spec:
        if not isinstance(spec["config"], str):
            raise ValueError("system.config must be a Scala mixin expression")
        for term in spec["config"].split("++"):
            m = re.fullmatch(r"\s*new\s+(WithNLargeBooms|WithNBigCores)\s*\(\s*([0-9]{1,2})\s*\)\s*", term)
            adapter = re.fullmatch(
                r'\s*new\s+WithNAdapterCores\s*\(\s*"([A-Za-z][A-Za-z0-9_]*)"\s*,\s*([0-9]{1,2})\s*\)\s*',
                term)
            if adapter and adapter[1] in adapters:
                n = integer(int(adapter[2]), 1, 64, "count")
                count += n
                chain.append(cpu.mixin(adapters[adapter[1]], n))
                continue
            if not m:
                raise ValueError(f"unsupported CDE mixin {term!r}")
            n = integer(int(m[2]), 1, 64, "count")
            count += n
            chain.append(f"new {m[1]}({n})")
    else:
        if not isinstance(spec["cores"], list):
            raise ValueError("system.cores must be a list")
        for group in reversed(spec["cores"]):
            fields(group, ("generator", "count"), "core")
            family = group.get("generator")
            n = integer(group.get("count", 1), 1, 64, "count")
            count += n
            if family in adapters:
                chain.append(cpu.mixin(adapters[family], n))
            elif family in FAMILIES:
                chain.append(f"new {FAMILIES[family][0]}({n})")
            else:
                raise ValueError(f"unsupported core generator {family!r} in this archive")
    integer(count, 1, 64, "total harts")
    return PREFIX % transactions + " ++ ".join(chain) + SUFFIX, count


class Backend:
    """One product may have several independently lowered Chisel event streams."""

    def __init__(self, out, profile=None):
        self.profile = os.getenv("FC_BACKEND", "fast") if profile is None else profile
        if self.profile not in BACKENDS:
            raise ValueError(f"FC_BACKEND must be one of {', '.join(BACKENDS)}")
        self.out = out
        self.stages = {}
        self.reset = None

    def select_reset(self, policy):
        if policy != "deterministic" or self.profile != "hw-only":
            raise ValueError("system.reset requires deterministic with the hw-only backend")
        self.reset = system.BoomReset()

    def lower(self, role, top, events, directory, *flags):
        def run(destination, profile):
            args = [DIRECT, events, profile, *flags]
            if top == "BoomTile" and profile in ("hw", "auto") and self.profile != "hw-synth":
                args.extend(["--observe-map", ROOT / "formal/NativeObservations.json"])
            result = subprocess.check_output(args, cwd=destination)
            print(result.decode().rstrip(), flush=True)
            report = json.loads(result)
            # Only auto and hw emit a capability decision.
            selected = report.get("backend", profile if profile in ("fast", "release") else None)
            allowed = ("hw", "fast") if profile == "auto" else (profile,)
            if selected not in allowed:
                raise ValueError(f"{top}: invalid backend decision {selected!r} for {profile}")
            return selected, report

        native_only = self.profile in ("hw-only", "hw-synth")
        selected, report = run(directory, "hw" if native_only else self.profile)
        fallback = report.get("fallback")
        decision = {"top": top, "backend": selected}
        if selected == "hw" and fallback:
            raise ValueError(f"{top}: unexpected fallback in native lowering")
        if report.get("synthesis_only"):
            decision.update({key: report[key] for key in ("synthesis_only", "simulation_assertions",
                                                          "simulation_prints", "inline_hints")})
        if self.profile == "auto" and selected == "fast":
            if not isinstance(fallback, str) or not fallback.strip():
                raise ValueError(f"{top}: missing FIRRTL fallback reason")
            decision["fallback"] = fallback
        if selected == "hw" and not native_only:
            # Only capability rejection inside direct can trigger fallback.
            # A failed reference export, translation or proof aborts publication.
            import hw_equiv

            with tempfile.TemporaryDirectory() as tmp:
                reference = Path(tmp)
                run(reference, "release")
                hw_equiv.prove(directory, reference, top, directory, lean)
            proof = directory / "HWEquiv.lean"
            if not proof.is_file():
                raise ValueError(f"{top}: missing native equivalence certificate")
            if directory != self.out:
                if top == "BoomTile":
                    # Publish the imported Lean modules and their state
                    # manifest beside the root certificate. The split RTL
                    # workspace is temporary, including compiled objects.
                    for pattern in ("Boom*.lean", "StateLayout.lean", "Boom*Trace.json"):
                        for path in directory.glob(pattern):
                            path.replace(self.out / path.name)
                proof = proof.replace(self.out / f"HWEquiv_{role}.lean")
            decision.update(reference="release", proof=proof.name)
        self.stages[role] = decision

    def record(self):
        audit = {"requested": self.profile, "stages": self.stages}
        if self.reset is not None:
            audit["reset"] = self.reset.audit()
        if self.profile == "hw-synth":
            if set(self.stages) != {"boom", "NativePlatform"} or not self.stages["boom"].get("synthesis_only"):
                raise ValueError("Incomplete native synthesis build")
            audit["verification"] = {"linked_import": True, "shared_fabric_and_wiring": True,
                                     "private_cache_and_core": False, "firrtl_equivalence": False}
        dump(self.out / "backend.json", audit)


class Product:
    def __init__(self, spec, assets, out, *, backend=None):
        self.backend = backend or Backend(out)
        fields(spec, ("name", "config", "cores", "cache", "memory", "interconnect", "reset",
                      "peripheral", "adapterParameters", "axiDepths"), "system")
        if "reset" in spec:
            self.backend.select_reset(spec["reset"])
        adapters = cpu.available(assets)
        masters = {k for k, d in adapters.items() if cpu.protocol(d) in cpu.AXI}
        depths = fields(spec.get("axiDepths", {}), masters, "axiDepths")
        for family, depth in depths.items():
            cpu.check_depth(depth)
            adapters[family]["depth"] = depth
        memory = fields(spec.get("memory", {}), ("size",), "memory")
        self.memory = capacity(memory.get("size", "256MiB"), 1 << 20, 1 << 30, "RAM")
        cache = fields(spec.get("cache", {}), ("shared",), "cache")
        self.lines = capacity(cache.get("shared", "16KiB"), 256, 64 << 10, "shared cache") // 16
        fabric = fields(spec.get("interconnect", {}), ("protocol", "portOrder", "transactions"), "interconnect")
        if fabric.get("protocol", "TileLink") != "TileLink":
            raise ValueError("the native interconnect requires TileLink")
        depth = fabric.get("transactions", 8)
        if type(depth) is not int or depth not in (4, 8, 16):
            raise ValueError("interconnect.transactions must be 4, 8 or 16")
        if "transactions" in fabric and not (assets / "NativeFabric.sv").exists():
            raise ValueError("recompile the legacy archive for a nonblocking fabric")
        self.expression, count = system_expression(spec, adapters, depth)
        self.order = fabric.get("portOrder", list(range(count)))
        if (not isinstance(self.order, list) or any(type(x) is not int for x in self.order) or
                sorted(self.order) != list(range(count))):
            raise ValueError("portOrder must contain each hart ID exactly once")
        self.assets = assets
        self.peripheral = None
        if "peripheral" in spec:
            opts = fields(spec["peripheral"], ("address", "parameters"), "peripheral")
            base = integer(opts.get("address"), 0x10000000, 0x7ffff000, "peripheral address")
            if base % 4096:
                raise ValueError("peripheral address must be 4 KiB aligned")
            image = assets / "peripheral.ir"
            if not image.exists():
                raise ValueError("compile the system with --peripheral to enable this device")
            top = name(signature(image)["top"])
            self.peripheral = {"top": top, "address": base}
            device = assets / "peripheral"
            device.mkdir()
            lower_module(assets, image, device, opts.get("parameters", {}), self.backend, "peripheral", top)
            inputs = {"clock": 1, "reset": 1, "io_valid": 1, "io_address": 12,
                      "io_wdata": 128, "io_wmask": 16}
            outputs = {"io_rdata": 128, "io_error": 1}
            self.proof = interface_proof(device, top, inputs | outputs)
            ports = json.loads((device / "ports.json").read_text())
            if set(ports) != inputs.keys() | outputs.keys() or any(
                pin["direction"] != ("input" if key in inputs else "output")
                for key, pin in ports.items()
            ):
                raise ValueError("incompatible peripheral interface")
            (out / "NativePeripheral.sv").write_text(system.contents(device))
            shutil.copyfile(device / "ports.json", out / "peripheral-ports.json")
        self.root = assets / "virtual"  # never materialize a source tree
        self.command = [CHISEL, "--library", assets / "upstream.ir", self.root]
        cfg = json.loads(subprocess.check_output([*self.command, "--config", self.root, self.expression]))
        self.transactions = cfg["memoryTransactions"]
        if self.transactions != depth:
            raise ValueError("CDE memory transaction depth disagrees with the spec")
        attachments = sorted(cfg["tiles"], key=lambda t: t["tileParams"]["tileId"])
        if (cfg["numTiles"] != count or [t["tileParams"]["tileId"] for t in attachments] != list(range(count))
                or cfg["beatBytes"] != 16 or cfg["cacheBlockBytes"] != 64 or cfg["hartBits"] != 10
                or cfg["monitorsEnabled"]):
            raise ValueError("incompatible CDE configuration or non-contiguous hart IDs")
        kinds = {attach: k for _, attach, k in FAMILIES.values()}
        self.tiles, self.adapters, self.limits = [], {}, {}
        for t in attachments:
            if t["type"] == "AdapterTileAttachParams":
                params = t["tileParams"]
                family = params["name"]
                if any(params.get(k) != v for k, v in cpu.geometry(adapters[family]).items()):
                    raise ValueError("incompatible CPU adapter CDE parameters")
                self.adapters[family] = adapters[family]
                self.limits[family] = params["endSourceId"]
                self.tiles.append(family)
            else:
                self.tiles.append(kinds[t["type"]])
        fields(depths, self.adapters, "axiDepths")
        configurable = {k for k, d in self.adapters.items() if d["kind"] == "module"}
        self.parameters = fields(spec.get("adapterParameters", {}), configurable, "adapterParameters")
        self.cpu_files = cpu.materialize(self, out, lower_module, system.contents)
        dump(out / "cde.json", dict(expression=self.expression, resolved=cfg))

    def tile(self, kind, work, out):
        work.mkdir()
        report = out / (kind + ".json")
        subprocess.run([*self.command, "--product-tile", self.root, self.root / (kind + ".scala"),
                        self.root / "large.json", report, work / "events.fcb",
                        str(self.tiles.count(kind)), self.expression], check=True)
        return json.loads(report.read_text())["design"]["boundary"]


def interface_proof(out, top, expected):
    """Extract the flat CIRCT ABI and bind user width constraints to it."""
    body = (out / (top + ".sv")).read_text()
    header = re.search(r"^module\s+" + re.escape(top) + r"\s*\((.*?)\);", body, re.M | re.S)
    if not header:
        raise ValueError(f"unable to find the emitted {top} interface")
    ports = {}
    for pin in header[1].strip().split(",") if header[1].strip() else []:
        match = re.fullmatch(r"\s*(input|output|inout)\s+(?:(?:wire|logic|reg|signed)\s+)*"
                             r"(?:\[\s*(\d+)\s*:\s*0\s*\]\s*)?([a-zA-Z_][\w$]*)\s*", pin)
        if not match or match[3] in ports:
            raise ValueError(f"unsupported or duplicate top-level port {pin!r}")
        ports[match[3]] = dict(direction=match[1], width=int(match[2] or 0) + 1)
    dump(out / "ports.json", ports)
    if not isinstance(expected, dict):
        raise ValueError("portWidths must map port names to integer widths")
    widths = [p["width"] for p in ports.values()]
    # Only integers enter the proof text. Each index is the position in the
    # final SV declaration, including implicit clock/reset ports.
    proof = ["import Std", "namespace ModuleInterface",
             f"def widths : List Nat := {widths}",
             "theorem positive : widths.all (fun n => decide (0 < n)) = true := by decide"]
    for key, width in sorted(expected.items()):
        if key not in ports:
            raise ValueError(f"missing required port {key}")
        integer(width, 1, 1 << 30, key)
        index = list(ports).index(key)
        proof.append(f"theorem port_{index} : widths[{index}]? = some {width} := by decide")
    return "\n".join([*proof, "end ModuleInterface", ""])


def lower_module(work, image, out, params, backend, role, top):
    if not isinstance(params, dict):
        raise ValueError("parameters must be a mapping")
    bindings = []
    for key, val in sorted(params.items()):
        for part in key.split("."):
            name(part)
        integer(val, -(1 << 31), (1 << 31) - 1, key)
        bindings.append(f"{key}={val}")
    events = work / "events.fcb"
    subprocess.run([CHISEL, "--run-module", events, image, *bindings], check=True)
    backend.lower(role, top, events, out)


def emit_module(work, assets, out, top, spec, backend):
    fields(spec, ("name", "parameters", "portWidths"), "module")
    lower_module(work, assets / "module.ir", out, spec.get("parameters", {}), backend, "module", top)
    proof = interface_proof(out, top, spec.get("portWidths", {}))
    with ThreadPoolExecutor(max_workers=1) as pool:
        job = pool.submit(lean, out, "Interface.lean", proof)
        system.check_rtl(out, top)
        job.result()


def elaborate(archive, spec, dest, *, profile=None):
    fields(spec, ("system", "module"), "spec")
    if len(spec) != 1:
        raise ValueError("expected one system or module specification")
    kind, options = next(iter(spec.items()))
    if not isinstance(options, dict):
        raise ValueError(f"{kind} must be a mapping")
    product_name = name(options.get("name", archive.stem))
    dest = (dest or Path("build/products") / product_name).absolute()
    if dest.is_symlink() or dest.resolve() in archive.resolve().parents:
        raise ValueError("output cannot be a symlink or contain the generator")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        work = Path(tmp)
        assets, out = work / "inputs", work / "output"
        assets.mkdir()
        out.mkdir()
        backend = Backend(out, profile)
        meta = read_generator(archive, assets)
        top = meta["top"]
        if (kind == "system") != (top == SYSTEM):
            raise ValueError(f"wrong specification kind for generator {top}")
        dump(out / "product.json", {"name": product_name, "spec": spec, "generator": meta})
        if backend.profile == "hw-synth" and top != SYSTEM:
            raise ValueError("hw-synth requires a Large BOOM system")
        if top == SYSTEM:
            product = Product(options, assets, out, backend=backend)
            count = len(product.tiles)
            core = product.tiles[0] if len(set(product.tiles)) == 1 else "mixed"
            top = system.verified_build(out, core, count, {}, lean, product=product)
        else:
            core, count = top, 0
            emit_module(work, assets, out, top, options, backend)
        backend.record()
        if meta["format"] == FORMAT:
            shutil.copyfile(assets / licensing.BUNDLE, out / licensing.BUNDLE)
        else:
            presets = {d["kind"].split("-")[0] for d in cpu.available(assets).values()}
            (out / licensing.BUNDLE).write_bytes(licensing.bundle(presets, extra=licensing.supplied()))
        synthesis = backend.profile == "hw-synth"
        publish(out, dest, core, count, top, "generator-hw-synthesis" if synthesis else "generator-" + kind)
    if synthesis:
        print(f"Synthesizable {top} in {dest}. Shared fabric and wiring checked. "
              "Private core checks and FIRRTL equivalence excluded.")
    else:
        print(f"Verified {top} in {dest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    compile_cli = actions.add_parser("compile")
    compile_cli.add_argument("--top", required=True)
    compile_cli.add_argument("--output", type=Path, required=True)
    compile_cli.add_argument("--fabric", type=Path)
    compile_cli.add_argument("--peripheral", type=Path)
    compile_cli.add_argument("--cpu-adapter", type=Path, action="append", default=[])
    compile_cli.add_argument("sources", type=Path, nargs="+")
    actions.add_parser("inspect").add_argument("archive", type=Path)
    emit = actions.add_parser("elaborate")
    emit.add_argument("--out", type=Path)
    emit.add_argument("--backend", choices=BACKENDS)
    emit.add_argument("archive", type=Path)
    args = parser.parse_args()
    try:
        if args.action == "compile":
            compile_generator(args.sources, args.top, args.output, args.fabric, args.peripheral,
                              args.cpu_adapter)
            print(f"Compiled {args.top} into {args.output}")
        elif args.action == "inspect":
            print(json.dumps(inspect_generator(args.archive), indent=2))
        else:
            elaborate(args.archive, json.load(sys.stdin), args.out, profile=args.backend)
    except (OSError, KeyError, TypeError, ValueError, zipfile.BadZipFile,
            subprocess.CalledProcessError) as error:
        raise SystemExit(f"generator: {error}") from error


if __name__ == "__main__":
    main()
