#!/usr/bin/env python3
"""Public CLI. Reuse compiled generators across processes with JVM launches blocked."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples"
DRIVER = ROOT / "target/release/fc"


def check_routes(mixed, peripheral):
    """Mutate the same linked wrapper with the negotiated contract fixed."""
    sys.path.insert(0, str(ROOT / "cold/chipyard"))
    import wiring_proof

    binary = ROOT / ".tools/lean/bin/lean"
    lean = os.getenv("LEAN") or (binary if binary.is_file() else "lean")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Route.lean"

        def case(product, old=None, new=None):
            bus = json.loads((product / "fabric.json").read_text())
            wrapper = (product / "NativeSystem.sv").read_text()
            if old:
                assert wrapper.count(old) == 1, old
                wrapper = wrapper.replace(old, new)
            code = wiring_proof.netlist(product, wrapper, bus)
            # Check just the two standalone obligations from Wiring.lean.
            if "peripheral" in bus:
                start = code.index("def deviceHW")
                lemma = (ROOT / "formal/DeviceWiring.lean.in").read_text()
                page = bus["peripheral"]["address"] >> 12
                code = code[start:code.index("def tile_routesActual")]
                code += "private theorem invert (x : Bool) : (x ^^ true) = !x := by cases x <;> rfl\n"
                code += lemma.replace("@page@", str(page))
                marker = "unsolved goals"
            else:
                code = code[code.index("def tile_routesActual"):]
                marker = "type mismatch"
            path.write_text(code)
            proc = subprocess.run([lean, "-DwarningAsError=true", path], text=True,
                                  capture_output=True, timeout=60)
            log = proc.stdout + proc.stderr
            assert proc.returncode == int(bool(old)), log[:800]
            if old:
                assert marker in log, log[:800]

        case(mixed)
        case(mixed, "a_bits_source[1][3:2] = '0", "a_bits_source[1][3:2] = '1")
        case(mixed, "b_bits_source[1][1:0]", "b_bits_source[1][3:2]")
        case(peripheral)
        case(peripheral, "20'h10000", "20'h10001")
        case(peripheral, "device_valid && selected", "device_valid && !selected")
        case(peripheral, "selected ? auxiliary_data : onboard_data", "selected ? onboard_data : auxiliary_data")


def test(work, boot):
    empty = work / "bin"
    empty.mkdir()
    # The CLI needs Python, but no Scala build tool or an external firtool.
    for command in ("java", "javac", "sbt", "scala", "scalac", "native-image", "firtool"):
        deny = empty / command
        deny.write_text('#!/bin/sh\necho "$0" >> "$FORBIDDEN"\nexit 99\n')
        deny.chmod(0o755)
    env = dict(os.environ, PATH=str(empty) + os.pathsep + os.environ["PATH"], CLASSPATH="",
               JAVA_HOME=str(empty), JDK_JAVA_OPTIONS="--invalid", FORBIDDEN=str(work / "forbidden"))

    def run(*args, fail=None):
        proc = subprocess.run([DRIVER, *args], cwd=work, env=env, capture_output=True, text=True)
        if fail:
            if proc.returncode <= 0 or fail not in (proc.stdout + proc.stderr):
                raise AssertionError((args, proc.returncode, proc.stdout, proc.stderr))
        elif proc.returncode:
            raise AssertionError((args, proc.returncode, proc.stdout, proc.stderr))
        return proc.stdout

    def product(lib, spec, output, fail=None, *, backend=None):
        if isinstance(spec, dict):
            (work / "current.json").write_text(json.dumps(spec))
            spec = work / "current.json"
        flags = ["--backend", backend] if backend else []
        log = run("elaborate", lib, "--spec", spec, "--out", output, *flags, fail=fail)
        if fail:
            return
        manifest = json.loads((output / "manifest.json").read_text())
        assert manifest["lean"] and manifest["rtl"]
        selected = json.loads((output / "backend.json").read_text())
        assert selected["requested"] == (backend or env.get("FC_BACKEND", "fast"))
        assert "backend.json" in manifest["sha256"]
        for stage in selected["stages"].values():
            if selected["requested"] in ("hw-only", "hw-synth"):
                assert stage["backend"] == "hw" and "reference" not in stage and "proof" not in stage
                assert all(not name.startswith("HWEquiv") for name in manifest["lean"])
                assert log.count('"mlir_ms"') == len(selected["stages"])
            elif stage["backend"] == "hw":
                assert stage["reference"] == "release"
                assert stage["proof"] in manifest["lean"]
                assert "theorem trace" in (output / stage["proof"]).read_text()
            elif selected["requested"] == "auto":
                assert stage["backend"] == "fast" and stage["fallback"]
            else:
                assert stage["backend"] == selected["requested"]
        for n, digest in manifest["sha256"].items():
            assert hashlib.sha256((output / n).read_bytes()).hexdigest() == digest
        assert not list(output.rglob("*.fcb"))
        return selected["stages"]

    module = work / "xor.fcgen"
    inputs = work / "inputs"
    inputs.mkdir()
    for filename in ("RotatingXor.scala", "Lane.scala"):
        shutil.copyfile(EX / filename, inputs / filename)
    args = ["compile-generator", "--sources", inputs, "--top", "RotatingXor", "--output"]
    run(*args, module)
    clone = work / "other.fcgen"
    run(*args, clone)
    assert module.read_bytes() == clone.read_bytes()
    shutil.rmtree(inputs)
    summary = json.loads(run("inspect-generator", module))
    assert [p["name"] for p in summary["interface"]["parameters"]] == ["n", "width"]
    assert summary["interface"]["parameters"][0]["default"] == "4"
    assert set(summary["sha256"]) == {"module.ir", "FC-LICENSES.txt"}
    with zipfile.ZipFile(module) as z:
        notices = z.read("FC-LICENSES.txt")
        assert (ROOT / "LICENSE").read_bytes() in notices
        assert (ROOT / "NOTICE").read_bytes() in notices
    for example, lanes, width in (("xor-small.yaml", 3, 12), ("xor-wide.json", 5, 20)):
        out = work / f"xor_{lanes}"
        product(module, EX / "products" / example, out)
        assert (out / "FC-LICENSES.txt").read_bytes() == notices
        ports = json.loads((out / "ports.json").read_text())
        assert len([p for p in ports if p.startswith("io_in_")]) == lanes
        assert ports["io_out"] == {"width": width, "direction": "output"}
        assert (out / "RotatingXor.sv").read_text().count("  Lane lane") == lanes

    # A failed proof or malformed specification must leave the last good
    # product untouched. The nonzero return needs to be the intended check.
    published = (out / "manifest.json").read_bytes()
    product(module, {"module": {"parameters": {"widht": 9}}}, out, "unknown or unused")
    product(module, {"module": {"parameters": {"n": 0}}}, out, "require")
    product(module, {"module": {"portWidths": {"io_out": 17}}}, out, "is false")
    assert (out / "manifest.json").read_bytes() == published
    with zipfile.ZipFile(module) as z, zipfile.ZipFile(clone, "w") as changed:
        changed.writestr("generator.json", z.read("generator.json"))
        changed.writestr("FC-LICENSES.txt", notices)
        changed.writestr("module.ir", z.read("module.ir")[:-2])
    run("inspect-generator", clone, fail="checksum mismatch")
    print("PASS generator relocation, two module specs, deterministic archive and publication guards")

    ras = work / "ras.fcgen"
    run("compile-generator", "--top", "BoomRAS", "--sources",
        ROOT / ".tools/upstream/boom/src/main/scala/v4/ifu/bpd/ras.scala", "--output", ras)
    # Dynamic vector indexing currently requires the FIRRTL lowering.
    # The explicit CLI selection must override even a strict environment.
    env["FC_BACKEND"] = "hw"
    rejected = work / "unsupported"
    product(ras, EX / "products/ras16.yaml", rejected, "native HW unsupported")
    product(ras, EX / "products/ras16.yaml", rejected, "native HW unsupported", backend="hw-only")
    assert not rejected.exists()
    for entries in (16, 32):
        out = work / f"ras{entries}"
        stages = product(ras, EX / f"products/ras{entries}.yaml", out, backend="auto" if entries == 16 else "fast")
        assert stages["module"]["backend"] == "fast"
        ports = json.loads((out / "ports.json").read_text())
        assert ports["io_read_idx"]["width"] == (entries - 1).bit_length()
    print("PASS two return-stack depths from one upstream BOOM generator")

    dev = work / "device.fcgen"
    run("compile-generator", "--sources", EX / "ProductRegister.scala",
        "--top", "ProductRegister", "--output", dev)
    reg = work / "reg"
    stages = product(dev, {"module": {"parameters": {"initial": 37}}}, reg)
    assert stages["module"]["backend"] == "hw"
    native = work / "native"
    product(dev, {"module": {"parameters": {"initial": 37}}}, native, backend="hw-only")
    assert (reg / "ProductRegister.sv").read_bytes() == (native / "ProductRegister.sv").read_bytes()
    assert (native / "Interface.lean").read_bytes() == (reg / "Interface.lean").read_bytes()
    # An unsuccessful native certificate must fail even under auto.
    # A fallback to FIRRTL would bypass the failing miter.
    published = (reg / "manifest.json").read_bytes()
    reject = work / "reject-equivalence"
    reject.write_text('#!/bin/sh\ncase "$*" in *HWEquiv.lean*) echo "rejected miter";; esac\nexit 1\n')
    reject.chmod(0o755)
    env["LEAN"] = str(reject)
    product(dev, {"module": {"parameters": {"initial": 18}}}, reg, "rejected miter", backend="auto")
    assert published == (reg / "manifest.json").read_bytes()
    if "LEAN" in os.environ:
        env["LEAN"] = os.environ["LEAN"]
    else:
        del env["LEAN"]
    del env["FC_BACKEND"]
    subprocess.run(["iverilog", "-g2012", "-s", "test", "-Ptest.INITIAL=37", "-o",
                    work / "reg.sim", "ProductRegister.sv", ROOT / "tests/product_register.sv"],
                   cwd=reg, check=True)
    subprocess.run(["vvp", work / "reg.sim"], cwd=reg, check=True, timeout=10)

    graph = work / "Custom.scala"
    graph.write_text((ROOT / "cold/chipyard/Fabric.scala").read_text().replace("systemBus", "myXbar"))
    lib = work / "soc.fcgen"
    run("compile-generator", "--top", "ChipyardSystem", "--sources", ROOT / ".tools/upstream",
        "--fabric", graph, "--peripheral", dev, "--output", lib)
    graph.unlink()
    dev.unlink()
    summary = json.loads(run("inspect-generator", lib))
    assert summary["interface"]["peripheral"]["top"] == "ProductRegister"
    for filename in ("rocket.json", "mixed.yaml", "peripheral.yaml"):
        # The mixed CPU product exercises the full private-cache proof suite,
        # which currently binds the FIRRTL-optimized BOOM interfaces.
        stages = product(lib, EX / "products" / filename, work / filename.split(".")[0],
                         backend="fast" if filename == "mixed.yaml" else "auto")
        if filename == "peripheral.yaml":
            assert stages["peripheral"]["backend"] == "hw"
            assert stages["peripheral"]["proof"] == "HWEquiv_peripheral.lean"
            assert stages["NativePlatform"]["backend"] == "hw"
            assert stages["NativePlatform"]["proof"] == "HWEquiv_NativePlatform.lean"
            assert stages["rocket"]["backend"] == "fast"
    # The synthesis experiment must exercise the whole 64-hart design
    # through the public CLI, with neither a reference nor a fallback.
    native64 = work / "native64"
    stages = product(lib, EX / "products/boom64.yaml", native64, backend="hw-synth")
    assert set(stages) == {"NativePlatform", "boom"}
    assert stages["boom"]["synthesis_only"] and stages["boom"]["simulation_assertions"] > 0
    assert not any("fallback" in stage for stage in stages.values())
    sys.path.insert(0, str(ROOT / "cold/chipyard"))
    from bench_system import synthesis_digest, system_digest
    synthesis_digest(native64)
    try:
        system_digest(native64)
    except RuntimeError as error:
        assert "Lean proof set" in str(error)
    else:
        raise AssertionError("Synthesis product passed the full verification gate")
    tile = (native64 / "BoomTile.sv").read_text()
    assert '.FORMAT("boom_timeout=%d")' in tile and '.WIDTH(5)' in tile and '.DEFAULT(13)' in tile
    assert "module plusarg_reader" in tile
    assert (native64 / "NativeSystem.sv").read_text().count("BoomTile tile_") == 64
    old = (native64 / "manifest.json").read_bytes()
    product(lib, EX / "products/mixed.yaml", native64, "homogeneous Large BOOM", backend="hw-synth")
    assert old == (native64 / "manifest.json").read_bytes()
    print("PASS 64-hart native HW synthesis, shared Lean checks and failed publication")
    mixed = work / "mixed"
    bus = json.loads((mixed / "fabric.json").read_text())
    assert bus["tiles"] == ["rocket", "rocket", "boom"]
    assert [e["sinkPort"] for e in bus["edges"][:-1]] == [1, 2, 0]
    assert bus["edges"][-1]["source"] == "myXbar.node"
    assert bus["regions"][0]["mask"] == (64 << 20) - 1
    assert "module lines_512x147(" in (mixed / "NativePlatform.sv").read_text()
    assert "module lines_2048x145(" in (work / "rocket/NativePlatform.sv").read_text()
    assert not (mixed / "NativePeripheral.sv").exists()
    peripheral = work / "peripheral"
    assert "peripheral@10000000" in (peripheral / "system.dts").read_text()
    assert "slots_unique" in (mixed / "Platform.lean").read_text()
    assert "ModuleInterface" in (peripheral / "Platform.lean").read_text()

    check_routes(mixed, peripheral)
    base = {"cores": [{"generator": "BigRocket"}]}
    alt = work / "relocated"
    product(lib, {"system": {**base, "peripheral": {"address": 0x30000000,
                                                     "parameters": {"initial": 19}}}}, alt)
    assert "peripheral@30000000" in (alt / "system.dts").read_text()
    assert (peripheral / "NativePeripheral.sv").read_bytes() != (alt / "NativePeripheral.sv").read_bytes()
    for patch, reason in (
        ({"cores": [{"generator": "LargeBoom", "parameters": {"robEntries": 192}}]}, "unsupported core"),
        ({"interconnect": {"portOrder": [0, 0]}}, "portOrder"),
        ({"interconnect": {"transactions": 3}}, "transactions must be"),
        ({"interconnect": {"transactions": True}}, "transactions must be"),
        ({"cores": [{"generator": "BigRocket", "count": 65}]}, "count must be"),
        ({"memory": {"size": "3MiB"}}, "power of two"),
        ({"peripheral": {"address": 0x10000001}}, "aligned"),
    ):
        product(lib, {"system": {**base, **patch}}, work / "reject", reason)
        assert not (work / "reject").exists()
    assert not (work / "forbidden").exists()
    print("PASS mixed CDE, custom fabric, device relocation, cache resizing and invalid specs")
    if boot:
        build = work / "sim"
        subprocess.run([os.getenv("VERILATOR", "verilator"), "--binary", "-j", "4", "--timing",
                        "-DSYNTHESIS", "--top-module", "test", "-Wno-fatal", "-Wno-PINMISSING",
                        "-Wno-TIMESCALEMOD", "-f", "filelist.f", "--Mdir", build,
                        ROOT / "tests/product_mmio_boot.sv"], cwd=peripheral, check=True)
        result = subprocess.check_output([build / "Vtest"], cwd=peripheral, text=True, timeout=60)
        assert "PASS product MMIO boot" in result
        print(result.splitlines()[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--boot", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(tmp), args.boot)
