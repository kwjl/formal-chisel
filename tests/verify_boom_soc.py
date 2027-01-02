"""Compose the qualified SRAM tile with the complete 64-hart shared transition."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from native_hw import ROOT, TOOLS, native_system, generator, hw_equiv
from boom_power_boot import exports, _source
from boom_reset import DIGESTS
import boom_sram
import boom_sram_proof
import boom_wiring
import flat_graphs
import original_boom
import private_banks
import private_certificate
import private_deep
import private_rows
import private_commands
import private_projected
import private_physical
import private_next
import private_ports
from circt_ssa import raw
from fabric_certificate import blocks, compile_fabric, literal
import soc_reset
from soc_reset import once


IRQS = {
    "auto_int_local_in_" + i: signal
    for i, signal in zip(("1_0", "1_1", "2_0", "3_0"), ("msip", "mtip", "meip", "seip"))
}
LINK = "auto_buffer_out_"
FIXED = {
    "clock": "clock",
    "reset": "reset",
    "auto_int_local_in_0_0": "1'b0",
    "auto_hartid_in": "10'd{}",
    "auto_reset_vector_in": "32'h10000",
}


def open_tiles(src, tile):
    """Expose every connected tile pin as a packed 64-wide controller port.

    Check all instance associations including explicitly unconnected pins.
    These checks specialize the port packing in the Lean harness to identity
    routing. A different permutation must not silently use that harness.
    """
    ins, outs = map(dict, (tile["inputs"], tile["outputs"]))
    tl = {n: w for n, w in (ins | outs).items() if n.startswith(LINK)}
    if len(tl) != 42 or ins.keys() != (tl.keys() & ins.keys()) | IRQS.keys() | (FIXED.keys() - {"clock"}):
        raise ValueError("unexpected tile ABI")
    found = []

    def check(m):
        i = len(found)
        if m[1] != str(i):
            raise ValueError("unexpected BOOM instance order")
        required = {n: f"{n}[{i}]" if n in tl else "" for n in outs}
        required.update({n: f"{s}[{i}]" for n, s in IRQS.items()})
        required.update({n: s.format(i) for n, s in FIXED.items()})
        required.update({n: f"{n}[{i}]" for n in tl})
        for line in m[2].split(",\n"):
            entry = re.fullmatch(r"    \.(\w+)\(([^()]*)\)", line)
            if not entry or required.pop(entry[1], None) != entry[2]:
                raise ValueError(f"unexpected BOOM connection at hart {i}: {line}")
        if required:
            raise ValueError("missing BOOM ports")
        found.append(i)
        return ""

    src = re.sub(r"  BoomTile tile_(\d+) \(\n(.*?)\n  \);\n", check, src, flags=re.S)
    if len(found) != 64 or "BoomTile" in src:
        raise ValueError("incomplete or extra BOOM instances")
    ports = []
    for name, width in tl.items():
        decl = "wire [63:0]" + (f"[{width - 1}:0]" if width > 1 else "") + " " + name
        src = once(src, f"  {decl};\n", "")
        ports.append(("output " if name in ins else "input ") + decl)
    src = once(src, "  wire [63:0] msip, mtip, meip, seip;\n", "")
    ports.extend("output wire [63:0] " + s for s in IRQS.values())
    return once(src, "\n);", ",\n  " + ",\n  ".join(ports) + "\n);")


def open_cache(platform, system, normal):
    """Expose the certified leaf's visible image and connected W0 packet."""
    logical, physical, body = soc_reset.platform_leaf(normal)
    leaf = boom_sram.parse(logical)
    if (
        (leaf.depth, leaf.width, leaf.clock) != (1024, 146, "W0_clk")
        or leaf.writes != (("W0_en", "W0_addr", "", "W0_data", 0),)
        or leaf.reads != (("R0_data", "R0_en", "R0_addr"),)
    ):
        raise ValueError("unrecognized shared RAM semantics")
    if platform != physical + body:
        raise ValueError("unexpected physical platform")
    ports = "  input wire [0:1023][145:0] fc_image,\n  output wire [156:0] fc_write,\n"
    body = once(body, "module NativePlatform(\n", "module NativePlatform(\n" + ports)
    system = once(system, "module NativeSystem(\n", "module NativeSystem(\n" + ports)
    system = once(
        system,
        "NativePlatform platform (\n",
        "NativePlatform platform (\n    .fc_image(fc_image), .fc_write(fc_write),\n",
    )
    pattern = (
        r"  lines_1024x146 lines_ext \(\n    \.fcClear \(reset\),\n"
        r"    \.R0_addr \(io_address\[13:4\]\),\n    \.R0_en   \(1'h1\),\n"
        r"    \.R0_clk  \(clock\),\n    \.R0_data \(_lines_ext_R0_data\),\n"
        r"    \.W0_addr \((io_refill_address\[13:4\]|_io_refill_address_13to4)\),\n"
        r"    \.W0_en   \((\w+)\),\n    \.W0_clk  \(clock\),\n"
        r"    \.W0_data \(\{io_refill_address\[31:14\], io_mem_rdata\}\)\n  \);"
    )
    match = re.search(pattern, body)
    if not match:
        raise ValueError("unrecognized shared RAM ports")
    body = once(
        body,
        match[0],
        f"""  assign _lines_ext_R0_data = fc_image[io_address[13:4]];
  assign fc_write = {{io_refill_address[31:14], io_mem_rdata, {match[1]}, {match[2]}}};""",
    )
    return body, system, logical, physical


def controller(folder, tile, normal):
    system = open_tiles((folder / "NativeSystem.sv").read_text(), tile)
    body, system, logical, physical = open_cache((folder / "NativePlatform.sv").read_text(), system, normal)
    controllers = [
        (folder / f"Native{name}.sv").read_text() for name in ("Devices", "Fabric", "Memory", "Responses")
    ]
    # Retain the exact fragments used by both CIRCT traversals for the
    # kernel wiring certificate. Never rerun the opening pass to prove them.
    (folder / "OpenPlatform.sv").write_bytes(body.encode())
    (folder / "OpenSystem.sv").write_bytes(system.encode())
    src = "\n".join([*controllers, body, system])

    sig, body = subprocess.check_output(
        [TOOLS / "circt-lean", "--array-registers", "--transition", "--signature",
         "--paired-replay", "NativeSystem", "soc", "-"],
        input=src.encode(),
    ).split(b"\n", 1)
    named, code, extra = hw_equiv.paired(body)
    if extra:
        raise ValueError("unexpected extra controller results")
    return json.loads(sig), code, named, logical, physical


def instantiate(template, replacements):
    code = (ROOT / "formal" / (template + ".lean.in")).read_text()
    for name, data in replacements.items():
        key = f"@{name}@"
        if key not in code:
            raise ValueError("missing template marker " + key)
        code = code.replace(key, str(data))
    if re.search("@[A-Z_]+@", code):
        raise ValueError("unexpanded proof term")
    return code


def fabric_proof(sig, operations, logical, physical, digests, streams, graphs):
    inputs, outputs = sig["inputs"], sig["outputs"]
    top = [i for i, (n, w) in enumerate(outputs) if n == "fault" or n.startswith("mem_axi4_0_")]
    if (
        len(top) != 27
        or sum(outputs[i][1] for i in top) != 201
        or len(outputs) != 53
        or sig["clock"] != "clock"
        or len(inputs) != 35
        or len(sig["state"]) != 1231
    ):
        raise ValueError("unexpected controller ABI")
    table = boom_sram_proof.table("shared", {"lines.sv": physical.encode()}, {"lines.sv": logical.encode()})
    return instantiate(
        "BoomFabric",
        dict(
            INPUTS="#" + str([w for n, w in inputs]),
            OUTPUTS="#" + str([w for n, w in outputs]),
            PORTS="#" + str(top),
            RESET=inputs.index(["reset", 1]),
            WRITE=outputs.index(["fc_write", 157]),
            STATE=len(sig["state"]),
            OPS=operations,
            HW=literal(sig, streams[0]),
            FIRRTL=literal(sig, streams[1]),
            RAW_HW=raw(sig, graphs[0], operations),
            RAW_FIRRTL=raw(sig, graphs[1], operations),
            BLOCKS=blocks(sig, operations),
            DIGESTS=json.dumps(digests, sort_keys=True),
            TABLE=table,
        ),
    )


def compile_module(out, tile, name, source, *, dependencies=()):
    from build import module_source

    meta = "".join(re.findall(r"^(?:meta import|import all) .+\n", source, flags=re.M))
    # Public definitions in a Lean module need exposed helpers. Promote
    # exactly the top-level private definitions from the legacy replay file.
    source = re.sub(r"^private def ", "def ", source.replace(meta, ""), flags=re.M)
    source = module_source(source, compact=False)
    source = source.replace("@[expose] public section", meta + "@[expose] public section", 1)
    if name in ("CIRCTTerms", "CIRCTRoute"):
        source = source.replace("\nmeta import ", "\npublic meta import ")
    large = name.startswith((
        "Bind", "Group", "SVProjection", "BoomSourceStep", "BoomFabricSourceLink",
        "BoomInbound", "BoomNative", "BoomBus", "BoomMore",
        "BoomManager", "BoomDevices", "BoomWriters", "BoomCommand", "BoomSharedWrites", "BoomVerified",
    )) or name.endswith(("Ports", "Registers", "CSR", "Buffers", "Attach", "Feedback"))
    (out / (name + ".lean")).write_text(source)
    compiler = os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean"
    subprocess.run(
        [
            compiler,
            "-DwarningAsError=true",
            "-DElab.async=false",
            *(["-s131072"] if large else []),
            "-o",
            name + ".olean",
            out.resolve() / (name + ".lean"),
        ],
        cwd=out,
        check=True,
        env=dict(
            os.environ,
            LEAN_PATH=os.pathsep.join(map(str, [out.resolve(), tile.resolve(), *dependencies])),
            LEAN_NUM_THREADS="1",
            LEAN_ABORT_ON_PANIC="1",
        ),
    )


def wiring(sig, tile):
    """Generate a pin for every index in the importer ABI, using actual widths."""
    ti, to = tile["inputs"], tile["outputs"]
    si, so = sig["inputs"], sig["outputs"]

    def port(name, width):
        return so.index([name, width])

    def drive(name, width):
        if name.startswith(LINK):
            i = to.index([name, width // 64])
            return f"send {width // 64} (fun h => (requests h){'.2' * i}.1.toNat)"
        if name == "fc_image":
            if width != 149504:
                raise ValueError("wrong shared cache width")
            return "(cache.pack (BoomSRAM.image ram)).toNat"
        if name == "reset":
            return "i.reset.toNat"
        if name == "external_irq" or name.startswith("mem_axi4_0_"):
            return f"(i.pins {width} {si.index([name, width])}).toNat"
        raise ValueError("unexpected controller input " + name)

    def receive(name, width):
        if name.startswith(LINK):
            return f"bus.getD {port(name, 64 * width)} 0 >>> ({width} * h.val)"
        if name in IRQS:
            return f"bus.getD {port(IRQS[name], 64)} 0 >>> h.val"
        return {
            "auto_hartid_in": "h.val",
            "reset": "rst.toNat",
            "auto_reset_vector_in": "65536",
            "auto_int_local_in_0_0": "0",
        }[name]

    def lines(abi, func):
        return "\n".join(f"    | {i} => {func(n, w)} -- {n}" for i, (n, w) in enumerate(abi))

    if ti.index(["reset", 1]) != 28 or len(ti) != 29 or len(to) != 58:
        raise ValueError("wrong tile interface")
    return instantiate(
        "BoomSoC", dict(REQUESTS=lines(si, drive), REPLIES=lines(ti, receive), WIRING="-- INSERT WIRING")
    )


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def linked_inputs(product, tile):
    report = json.loads((tile / "BoomFullTrace.json").read_text())
    if (
        report["physical_digests"] != DIGESTS
        or report["open_reads"]
        or report["sram_import_assumptions"] != {}
        or report["reset"] != "independentSRAM"
        or report["sram_edge_theorems"] != ["hwImport", "firrtlImport"]
    ):
        raise ValueError("missing closed SRAM tile")
    manifest = json.loads((product / "manifest.json").read_text())
    bus = json.loads((product / "fabric.json").read_text())
    backend = json.loads((product / "backend.json").read_text())
    names = (product / "filelist.f").read_text().splitlines()
    expected = ["BoomTile.sv", *sorted(soc_reset.RENDER), "NativeSystem.sv"]
    if (
        names != expected
        or names != manifest["rtl"]
        or manifest["top"] != "NativeSystem"
        or manifest["harts"] != 64
        or bus["tiles"] != ["boom"] * 64
        or bus["cacheLines"] != 1024
        or bus["transactions"] != 8
        or backend["reset"] != native_system.BoomReset.expected()
        or backend["requested"] != "hw-only"
        or len(manifest["lean"]) != 67
    ):
        raise ValueError("expected the verified boom64-reset product")
    for name in names + ["bootrom.bin", "fabric.json", "filelist.f", *manifest["lean"]]:
        if manifest["sha256"][name] != sha(product / name):
            raise ValueError(f"modified product input {name}")
    if any(stage["backend"] != "hw" or stage.get("fallback") for stage in backend["stages"].values()):
        raise ValueError("expected native HW lowering for both tile and platform")
    native_system.certificate(product, bus["tiles"])
    return bus, names, report


def private_proofs(out, tile, report, abi):
    """Check the exact SSA and replay streams from the symbolic tile import."""
    for module in ("NativeRewrite", "CIRCTSlice", "CIRCTPrivate", "CIRCTTrace", "CIRCTPorts",
                   "CIRCTMemory", "CIRCTNext", "CIRCTStore", "CIRCTBank", "CIRCTQueue"):
        compile_module(out, tile, module, (ROOT / "formal" / (module + ".lean")).read_text())
    feedback = set(report["initial_fields"]).union(*report["tail_updates"].values())
    if len(feedback) != 17290 or report["closed_fields"] != len(feedback):
        raise ValueError("incomplete BOOM feedback set")
    records = {}
    for side, name in (("hw", "PrivateHW"), ("firrtl", "PrivateFIRRTL")):
        named, replay = ((tile / f"{side}.{ext}").read_bytes() for ext in ("ssa", "ops"))
        sig = json.loads(named.partition(b"\n")[0])
        if sig["clock"] != "clock" or any(sig[key] != abi[key] for key in ("inputs", "outputs")):
            raise ValueError("wrong private graph interface")
        term, stats = private_certificate.data(named, replay, feedback)
        private_certificate.compile_private(compile_module, out, tile, name, term, stats)
        code = private_ports.binding(tile, side, name, named)
        compile_module(out, tile, name + "Ports", code)
        updates = private_next.compile_next(compile_module, out, tile, name, named, feedback)
        if ((updates["retained_memories"], updates["retained_writes"]) != (96, 339)
                or updates["scalar_registers"] + updates["memories"] != stats["state"]):
            raise ValueError("incomplete private next-state extraction")
        records[side] = dict(**stats, theorem=name + ".certified", observation=name + ".outputs",
                             updates=updates)
        print(f"PASS {name} lowering, symbolic outputs and all next states", flush=True)
    compile_module(out, tile, "PrivatePair", private_ports.paired(tile))
    compile_module(out, tile, "PrivateBridge", private_ports.bridge(tile))
    compile_module(out, tile, "CIRCTFeedback", (ROOT / "formal/CIRCTFeedback.lean").read_text())
    private_banks.compile_banks(compile_module, out, tile, records)
    for module in ("CIRCTImmediate", "CIRCTQueueLink"):
        compile_module(out, tile, module, (ROOT / "formal" / (module + ".lean")).read_text())
    compile_module(out, tile, "CIRCTOutbound", private_banks.outgoing(tile))
    deep = private_deep.compile_deep(compile_module, out, tile, feedback)
    rows = private_rows.compile_rows(compile_module, out, tile)
    packets = private_commands.compile_commands(compile_module, out, tile)
    projected = private_projected.compile_projected(compile_module, out, tile)
    if packets["hw"]["projected"] != projected or projected != 10:
        raise ValueError("missing native SRAM projection proof")

    def attach(side):
        compile_module(out, tile, f"Attached{side}Ports", private_deep.connections(tile, side))

    # Independent imports permit one kernel process per export.
    workers = min(2, max(1, int(os.getenv("FC_LEAN_JOBS", "4"))))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(attach, (side for side, _ in private_rows.BACKENDS)))
    for side, name in private_rows.BACKENDS:
        records[side].update(
            successors=deep[side], raw_rows=rows[side], commands=packets[side],
            command_theorem=name + ".commands", image_theorem=name + ".allImages",
        )
    private_physical.compile_physical(compile_module, out, tile)
    compile_module(out, tile, "StoreProjectedPorts", private_physical.projected(tile))
    compile_module(out, tile, "CIRCTComplete", (ROOT / "formal/CIRCTComplete.lean").read_text())
    print("PASS both exports, 180 additional banks and all 96 SRAM images per export", flush=True)
    return records


def bind(work, product, out, tile):
    bus, names, report = linked_inputs(product, tile)
    private = {f"{side}.{ext}": sha(tile / f"{side}.{ext}")
               for side in ("hw", "firrtl") for ext in ("ssa", "ops")}
    if private != report["private_sha256"]:
        raise ValueError("stale private exports")
    designs = exports(work / "tiles")
    graphs = []
    signatures, streams, leaves, abis, digests = [], [], [], [], {}
    for k, design in zip(("hw", "firrtl"), designs, strict=True):
        folder = work / k
        folder.mkdir()
        shutil.copyfile(product / "bootrom.bin", folder / "bootrom.bin")
        backend = generator.Backend(folder, "hw-only" if k == "hw" else "release")
        native_system.platform(folder, folder, bus, scala_backend=backend)
        normal = (folder / "NativePlatform.sv").read_text()
        (folder / "NativePlatform.sv").write_text(soc_reset.platform(normal))
        for name in names:
            if name not in ("BoomTile.sv", "NativePlatform.sv"):
                shutil.copyfile(product / name, folder / name)
        rtl = _source(design, k)
        (folder / "BoomTile.sv").write_text(rtl)
        for name in original_boom.SOURCES:
            shutil.copyfile(folder / name, out / f"{k}.{name}")
        (folder / "filelist.f").write_text("\n".join(names) + "\n")
        digests[k] = {name: sha(folder / name) for name in names}
        if k == "hw" and any(digests[k][f] != sha(product / f) for f in names):
            raise ValueError("fresh native exports differ from the published product")
        # Read the elaborated port types while verifying the complete
        # linked design. Both the symbolic and Moore ABIs sort by name.
        ports = json.loads(
            subprocess.check_output(
                [TOOLS / "check-sv", "--ports-of", "BoomTile,NativeSystem", "NativeSystem", *names],
                cwd=folder,
            )
        )

        def interface(module, pins_by_name=ports):
            pins = pins_by_name[module]
            if pins["clock"] != {"width": 1, "direction": "input"}:
                raise ValueError("wrong clock on " + module)
            return {
                d + "s": sorted(
                    [n, t["width"]] for n, t in pins.items() if t["direction"] == d and n != "clock"
                )
                for d in ("input", "output")
            }

        abi = interface("BoomTile")
        if abi["outputs"] != report["outputs"]:
            raise ValueError("unexpected tile outputs")
        abis.append(abi)
        sig, code, named, logical, physical = controller(folder, abi, normal)
        graphs.append(named)
        (out / (k + ".ssa")).write_bytes(named)
        for side, top in interface("NativeSystem").items():
            external = [
                item
                for item in sig[side]
                if not item[0].startswith(LINK) and item[0] not in (*IRQS.values(), "fc_image", "fc_write")
            ]
            if external != top:
                raise ValueError("external controller ports differ from the system")
        signatures.append(sig)
        streams.append(code)
        leaves.append((logical, physical))
        (out / (k + ".widths")).write_text(" ".join(str(w) for _, w in sig["state"]))
        (out / (k + ".ops")).write_bytes(code)
        (out / (k + ".json")).write_text(json.dumps(sig, indent=2) + "\n")
    if any(a != b for a, b in (signatures, streams, leaves, abis)):
        raise ValueError("different controller programs, interfaces or RAM definitions")
    sig = signatures[0]
    (out / "tile.json").write_text(json.dumps(abis[0], indent=2) + "\n")
    instructions = len(streams[0].split(b"outputs\n")[0].splitlines())
    for module in ("RTLReplay", "RTLReset", "FabricReset", "CIRCTSSA", "CIRCTBinding"):
        compile_module(out, tile, module, (ROOT / "formal" / (module + ".lean")).read_text())
    fabric = fabric_proof(sig, instructions, *leaves[0], digests, streams, graphs)
    compile_fabric(compile_module, out, tile, fabric)
    source = boom_wiring.certify(wiring(sig, abis[0]), sig, abis[0], work, leaves[0][1])
    compile_module(out, tile, "BoomSoC", source)
    records = private_proofs(out, tile, report, abis[0])
    for name in flat_graphs.MODULES:
        compile_module(out, tile, name, (ROOT / "formal" / (name + ".lean")).read_text())
    structure = original_boom.verify(
        out, tile, lambda name, src: compile_module(out, tile, name, src),
        images=lambda: flat_graphs.check(out, tile, emit=True),
    )
    subprocess.run(
        [
            os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean",
            "-DwarningAsError=true",
            ROOT / "formal/BoomSoCAudit.lean",
        ],
        check=True,
        env=dict(
            os.environ,
            LEAN_PATH=os.pathsep.join(map(str, [out.resolve(), tile.resolve()])),
            LEAN_NUM_THREADS="1",
            LEAN_ABORT_ON_PANIC="1",
        ),
    )
    ext = [(n, w) for n, w in sig["outputs"] if n.startswith("mem_axi4_0_") or n == "fault"]
    return dict(
        theorem="BoomSoC.independent64",
        source_theorem="BoomSoC.sourceIndependent64",
        qualification="BoomSoC.qualified64",
        harts=64,
        reset="first rising edge",
        outputs=ext,
        output_bits=sum(w for _, w in ext),
        tile_outputs=len(abis[0]["outputs"]),
        tile_feedback=report["closed_fields"],
        shared_registers=len(sig["state"]),
        shared_bits=sum(w for _, w in sig["state"]),
        shared_cache=dict(rows=1024, width=146, validity_bits=1024),
        instructions=instructions,
        rtl_sha256=digests,
        program_sha256=sha(out / "hw.ops"),
        ssa_sha256={k: sha(out / f"{k}.ssa") for k in ("hw", "firrtl")},
        translation="BoomFabric.links",
        private_graphs=records,
        private_sha256=private,
        private_output_theorem="PrivatePair.agree",
        private_observation_trace="PrivateBridge.trace64",
        private_lowered_trace="PrivateBridge.lowered64",
        private_successors="CIRCT observations, all 188 feedback banks and 96 physical SRAM commands",
        private_graph_trace="CIRCTSSA.Deep.independent64",
        private_graph_source_trace="CIRCTSSA.Deep.source64",
        private_graph_qualification="CIRCTSSA.Deep.qualified64",
        original_rtl=dict(
            qualification="CIRCTSSA.Shell.Verified.qualified64",
            previous_native="CIRCTSSA.Shell.Native.qualified64",
            private_captures="CIRCTSSA.Writers.checked",
            command_ports="CIRCTSSA.Shell.Verified.commands",
            shared_overwrite="CIRCTSSA.SharedWrites.complete",
            manager="BoomManager.checked",
            devices="BoomDevices.checked",
            previous_step="CIRCTSSA.Shell.SourceStep.qualified64",
            read_ports="CIRCTSSA.MemorySource.ReadSV.checked",
            registered_reads="CIRCTSSA.PipeLink.checked",
            shared_memory="BoomBus.checked",
            tile_interface="CIRCTSSA.Shell.Original.qualified64",
            successor_banks=["CIRCTSSA.Shell.Native.hwNext", "CIRCTSSA.Shell.Native.refNext"],
            physical_commands="CIRCTSSA.MemorySource.checked",
            shared_responses="BoomFabricSource.checked",
            outputs=["CIRCTSSA.Shell.Status.outputsHW", "CIRCTSSA.Shell.Status.outputsRef"],
            elision="CIRCTSSA.Shell.Elision.eliminated",
            reader_sha256=sha(original_boom.READER),
            structure=structure,
            scope=("Source outputs, all eight immediate banks, five outer queue commands, "
                   "155 SRAM read registers, 91 more commands (334 writes) at parent nets, "
                   "3254/1396 private captures, responses, AXI master, 812 manager and "
                   "389 device/platform state updates. Uncovered private writers, net resolution, "
                   "upstream combinational logic and parts of fabric control/data use imported graphs."),
        ),
        packed_rtl=dict(
            qualification="CIRCTSSA.SV.qualified64",
            simulation=["CIRCTSSA.SV.hw64", "CIRCTSSA.SV.ref64"],
            transport="CIRCTSSA.Wire.exactBytes",
            reader_sha256=sha(flat_graphs.READER),
            sha256={name: sha(out / name) for name in flat_graphs.FILES},
        ),
        private_immediate_trace="CIRCTSSA.Immediate.independent64",
        private_extraction=["CIRCTSSA.Feedback.hw64", "CIRCTSSA.Feedback.firrtl64"],
        private_queues=[f"{name}.physicalQueue{i}" for name in ("PrivateHW", "PrivateFIRRTL") for i in (2, 3, 4)],
        private_packet_theorem="CIRCTSSA.Memory.physicalPacket",
        wiring="BoomSoC.Wiring.checked",
        controller_abi_sha256=sha(out / "hw.json"),
        proofs_sha256={p.name: sha(p) for p in [tile / "BoomFullTrace.lean", *sorted(out.glob("*.lean"))]},
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--product", type=Path, default=ROOT / "build/products/boom64-hw-reset")
    parser.add_argument("--tile", type=Path, default=ROOT / "build/native-hw/command")
    parser.add_argument("--out", type=Path, default=ROOT / "build/native-hw/soc")
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    report = args.out / "BoomSoC.json"
    report.unlink(missing_ok=True)
    (args.out / "BoomAxioms.json").unlink(missing_ok=True)
    with tempfile.TemporaryDirectory() as work:
        result = bind(Path(work), args.product, args.out, args.tile)
    report.write_text(json.dumps(result, indent=2) + "\n")
    print("PASS independent64, 64 BOOM tiles, 27 SoC pins and all 58 outputs per tile")


if __name__ == "__main__":
    main()
