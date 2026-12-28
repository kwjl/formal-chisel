"""Cross-check products from make protocol-products and reject corrupted links."""

import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from generator_adapters import FC, ROOT, data, native_system, write

ARCHIVE = ROOT / "build/generators/protocols.fcgen"
PRODUCTS = ROOT / "build/products"


def public():
    info = json.loads(subprocess.check_output([FC, "inspect-generator", ARCHIVE]))
    registry = info["interface"]["adapters"]
    assert registry["CVA6"]["depth"] == 4 and registry["IbexTLC"]["probeSource"] == 1
    for name, tiles, slots, depth in (
        ("ibex_tlc", ["IbexTLC"] * 2, [1, 0], None),
        ("cva6_axi", ["CVA6"], [0], 8),
        ("tlc_axi", ["IbexTLC", "CVA6", "rocket"], [1, 2, 0], 4),
        (
            "protocols64",
            ["IbexTLC"] * 16 + ["CVA6"] * 16 + ["Ibex"] + ["rocket"] * 15 + ["boom"] * 16,
            list(range(64)),
            16,
        ),
    ):
        out = PRODUCTS / name
        assert data(out / "product.json")["generator"]["sha256"] == info["sha256"]
        manifest = data(out / "manifest.json")
        assert manifest["top"] == "NativeSystem" and manifest["lean"] == ["Platform.lean"]
        for f, digest in manifest["sha256"].items():
            assert hashlib.sha256((out / f).read_bytes()).hexdigest() == digest
        fabric = data(out / "fabric.json")
        assert fabric["tiles"] == tiles
        assert [e["sinkPort"] for e in fabric["edges"][:-1]] == slots
        impl = manifest["rtl"]
        assert ("NativeAXI4TL.sv" in impl) == ("CVA6" in tiles)
        assert ("NativeWordTL.sv" in impl) == ("Ibex" in tiles)
        assert ("LICENSE.ibex" in manifest["sha256"]) == ("IbexTLC" in tiles)
        assert ("LICENSE.cva6" in manifest["sha256"]) == ("CVA6" in tiles)
        if depth:
            assert fabric["adapters"]["CVA6"]["depth"] == depth
            unit = (out / registry["CVA6"]["file"]).read_text()
            count = 5 if len(tiles) == 1 else 0
            assert f".CACHE_REG_CNT(64'h{count})" in unit
            assert "theorem cache_map" in (out / "Platform.lean").read_text()
    print("PASS four verified products from one generator, up to 64 harts and five CPU families")


def negatives(root):
    folder = root / "corrupted"
    shutil.copytree(PRODUCTS / "tlc_axi", folder)
    bus = data(folder / "fabric.json")
    top = folder / "NativeSystem.sv"
    original = top.read_text()
    for source, change in (
        (".DEPTH(4)", ".DEPTH(2)"),
        ("wire [63:0] axi4_1_io_axi_wdata;", "wire [31:0] axi4_1_io_axi_wdata;"),
        ("io_tl_b_valid(auto_buffer_out_b_valid[1])", "io_tl_b_valid(auto_buffer_out_b_valid[2])"),
        ("io_tl_e_valid(auto_buffer_out_e_valid[1])", "io_tl_e_valid(auto_buffer_out_e_valid[0])"),
        ("io_axi_rid(axi4_1_io_axi_rid)", "io_axi_rid(axi4_1_io_axi_bid)"),
        ("PROBE_SOURCES(12'h10)", "PROBE_SOURCES(12'h1)"),
    ):
        assert source in original
        top.write_text(original.replace(source, change, 1))
        try:
            native_system.certificate(folder, bus["tiles"], 128 << 20, 1024, [2, 0, 1], bus["adapters"])
        except ValueError as err:
            assert "CPU" in str(err) or "coherence manager" in str(err), err
        else:
            raise AssertionError(f"accepted mutation {change}")
    lean = os.getenv("LEAN") or ROOT / ".tools/lean/bin/lean"
    proof = (folder / "Platform.lean").read_text()
    for old, bad in (("16 / 16^slot", "1 / 16^slot"), ("[(4, 2, 4, 8, 16, 0)]", "[(5, 2, 4, 8, 16, 0)]")):
        assert old in proof
        wrong = root / "Bad.lean"
        wrong.write_text(proof.replace(old, bad, 1))
        p = subprocess.run([lean, wrong], text=True, capture_output=True, check=False)
        assert p.returncode and "is false" in p.stdout + p.stderr
    print("PASS mutation checks for probe IDs, B/E channels, AXI ID routes, depths and Lean witnesses")


def chisel_modules(root):
    import cpu_adapters as cpu

    # Synthetic ABI fixtures. Drive idle outputs so only the compiler and
    # linker are under test. The separate boot tests execute real CPUs.
    def run(*args):
        subprocess.run([FC, *args], check=True, cwd=root)

    args = []
    for name, profile in (
        ("CacheFixture", {"protocol": "tlc", "endSourceId": 1}),
        ("AxiFixture", {"protocol": "axi4", "idBits": 7}),
    ):
        ins, outs = cpu.interface(profile)
        fields = []
        drives = []
        for pin, width in (ins | outs).items():
            port = pin.removeprefix("io_")
            if pin in ("clock", "reset"):
                continue
            typ = "Input" if pin in ins else "Output"
            fields.append(f"    val {port} = {typ}(UInt({width}.W))")
            if pin in outs:
                drives.append(f"  io.{port} := 0.U")
        scala = root / f"{name}.scala"
        scala.write_text(
            "\n".join(
                [
                    "import chisel3._",
                    f"class {name} extends Module {{",
                    "  val io = IO(new Bundle {",
                    *fields,
                    "  })",
                    *drives,
                    "}",
                    "",
                ]
            )
        )
        image = root / f"{name}.fcgen"
        run("compile-generator", "--top", name, "--sources", scala, "--output", image)
        scala.unlink()
        path = root / f"{name}.json"
        write(path, dict(profile, name=name, isa="rv64i", top=name, generator=image.name))
        args.extend(["--cpu-adapter", path])
    archive = root / "detached.fcgen"
    run(
        "compile-generator",
        "--top",
        "ChipyardSystem",
        "--sources",
        ROOT / ".tools/upstream",
        *args,
        "--output",
        archive,
    )
    for f in root.glob("*Fixture.*"):
        f.unlink()
    spec = root / "both.json"
    write(spec, {"system": {"cores": [{"generator": "AxiFixture"}, {"generator": "CacheFixture"}]}})
    out = root / "both"
    run("elaborate", archive, "--spec", spec, "--out", out)
    pins = data(out / "cpu-ports.json")
    assert pins["CacheFixture"]["io_tl_b_bits_source"]["width"] == 1
    assert pins["AxiFixture"]["io_axi_bid"]["width"] == 7
    print("PASS standalone Chisel module archives linked at minimum TL-C and 7-bit AXI ID widths")


if __name__ == "__main__":
    public()
    with tempfile.TemporaryDirectory() as tmp:
        negatives(Path(tmp))
        chisel_modules(Path(tmp))
