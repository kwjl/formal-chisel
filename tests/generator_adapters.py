"""Offline public products and private delivery tests, all using public fixtures."""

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
from pathlib import Path

from core_skills import run

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "cold/chipyard"
FC = ROOT / "target/release/fc"
SPECS = ROOT / "examples/products"
sys.path.insert(0, str(HERE))
import ibex
import native_system


def data(path):
    return json.loads(path.read_text())


def write(path, obj):
    path.write_text(json.dumps(obj))


def check_fabric_proofs(product):
    manifest = data(product / "manifest.json")
    assert manifest["top"] == "NativeSystem"
    tiles = data(product / "fabric.json")["tiles"]
    expected = native_system.FABRIC_PROOFS | native_system.cache_proofs(tiles) | {"Platform.lean"}
    if "NativeAXI4TL.sv" in manifest["rtl"]:
        expected.add("Bridge.lean")
    assert sorted(expected) == sorted(manifest["lean"])
    assert expected == {p.name for p in product.glob("*.lean")}
    for name, theorem in (("Ingress", "served"), ("Ports", "progress"), ("Selection", "issue_phase"),
                          ("Live", "retires"), ("AXILive", "returns"), ("Cache", "coherent"),
                          ("CacheLive", "read_returns"), ("Bridge", "burst_service"),
                          ("Isolation", "isolated"), ("Isolation", "no_early_response"),
                          ("Coherence", "handoff"), ("Coherence", "read_from_A"),
                          ("Coherence", "write_from_C"), ("Wiring", "connected"),
                          ("GrantOrder", "serial"), ("GrantOrder", "crossing"),
                          ("Hazard", "revoke"), ("Hazard", "no_install"), ("Hazard", "no_read"),
                          ("Flights", "source"), ("Transit", "Route.origin"),
                          ("ProbeClock", "closed"), ("Global", "coherence"), ("Global", "latest"),
                          ("Global", "competing"), ("Global", "recalled"),
                          ("Global", "exclusive_install"), ("Visibility", "handoff"),
                          ("BoomALU", "scalar"), ("RocketALU", "scalar"),
                          ("Snoop", "step"), ("Collector", "first"), ("Match", "sampled"),
                          ("ReplyManager", "source"), ("Reply", "request"), ("Reply", "matching"), ("Tag", "sample"),
                          ("Tag", "hit"), ("TagLoad", "respond"), ("TagLoad", "all_masks"),
                          ("Load", "format_full"), ("LoadLSU", "clocked"), ("RVFI", "load_result"),
                          ("LoadMiss", "uncached"), ("LoadLSU", "to_core"), ("CoreLoad", "every"),
                          ("LoadGrant", "every"), ("Latest", "load"), ("Latest", "remote_load"),
                          ("Refill", "captured"), ("Refill", "committed"),
                          ("Permission", "metadata_step"), ("Probe", "dirty_barrier"),
                          ("Memory", "response_step"), ("Cache", "read_index"), ("Permission", "tag_readback"),
                          ("Network", "Router.source_pin"), ("Ingress", "pins"), ("Grants", "broadcast"),
                          ("BufferGraph", "packed_edge"), ("BufferGraph", "buffer3_step"),
                          ("BufferGraph", "buffer4_step"), ("Buffers", "fifo"), ("Xbar", "route"), ("Private", "invalidate"),
                          ("Data", "writeback"), ("Eviction", "release_data"),
                          ("Eviction", "dirty_response"), ("Eviction", "dirty_revoke"),
                          ("Grants", "replay_safe"), ("Replay", "authority"),
                          ("Probe", "wired_dirty"), ("Private", "revoke_history"),
                          ("Private", "miss_until_install"), ("Buffers", "two_buffers")):
        if name + ".lean" in expected:
            source = (product / (name + ".lean")).read_text()
            assert re.search(rf"^theorem {re.escape(theorem)}\s", source, re.M), (name, theorem)
    for name in manifest["lean"]:
        assert hashlib.sha256((product / name).read_bytes()).hexdigest() == manifest["sha256"][name]
    composition = (product / "Composition.lean").read_text()
    for name in ("owner_probed", "atomicity", "write_once", "captured_read", "atomic_beats",
                 "sc_from_history", "no_store"):
        assert f"theorem {name}" in composition
    assert not list(product.glob("*.olean"))
    atomic = (product / "Atomic.lean").read_text()
    assert "theorem modified_correct" in atomic
    for name in ("request_correct", "reply_correct"):
        assert (f"theorem {name}" in atomic) == ("NativeAXI4TL.sv" in manifest["rtl"])


def public(root):
    denied = root / "bin"
    denied.mkdir()
    for command in ("java", "javac", "scalac", "scala", "sbt", "native-image", "firtool", "curl"):
        file = denied / command
        file.write_text('#!/bin/sh\ntouch "$FORBIDDEN"\nexit 99\n')
        file.chmod(0o755)
    log = root / "forbidden"
    env = dict(
        os.environ,
        PATH=str(denied) + os.pathsep + os.environ["PATH"],
        JAVA_HOME=str(denied),
        FORBIDDEN=str(log),
        JDK_JAVA_OPTIONS="--invalid",
    )

    def fc(*args, fail=None):
        p = subprocess.run(
            [FC, *args], cwd=root, env=env, text=True, capture_output=True, check=False, timeout=120
        )
        if fail:
            assert p.returncode and fail in p.stderr, p.stderr
        elif p.returncode:
            raise AssertionError(p.stderr)
        return p.stdout

    archive = root / "system.fcgen"
    for dest in (archive, root / "copy.fcgen"):
        fc(
            "compile-generator",
            "--top",
            "ChipyardSystem",
            "--sources",
            ROOT / ".tools/upstream",
            "--cpu-adapter",
            "ibex",
            "--output",
            dest,
        )
    assert archive.read_bytes() == (root / "copy.fcgen").read_bytes()
    info = json.loads(fc("inspect-generator", archive))["interface"]
    assert info["adapters"]["Ibex"]["bootOffset"] == 128
    assert info["generators"]["Ibex"] == "WithNAdapterCores"
    for spec, types, slots in (
        ("ibex-pair", ["Ibex", "Ibex"], [0, 1]),
        ("ibex-rocket", ["Ibex", "rocket"], [1, 0]),
        ("ibex-rocket-boom", ["Ibex", "Ibex", "rocket", "boom"], [1, 3, 2, 0]),
        ("rocket", ["rocket", "rocket"], [0, 1]),
    ):
        product = root / spec
        fc(
            "elaborate",
            archive,
            "--spec",
            SPECS / (spec + (".json" if spec == "rocket" else ".yaml")),
            "--out",
            product,
        )
        m = data(product / "manifest.json")
        check_fabric_proofs(product)
        for f, digest in m["sha256"].items():
            assert hashlib.sha256((product / f).read_bytes()).hexdigest() == digest
        fabric = data(product / "fabric.json")
        assert fabric["tiles"] == types
        assert [e["sinkPort"] for e in fabric["edges"][:-1]] == slots
        if "Ibex" not in types:
            assert not (product / "cpu-0.sv").exists() and "adapters" not in fabric
            continue
        assert all((product / f).is_file() for f in ("LICENSE.ibex", "LICENSE.wrapper", "CREDITS.md"))
        assert (product / "NativeSystem.sv").read_text().count("NativeWordTL bridge_") == types.count("Ibex")
        for edge, kind in zip(fabric["edges"][:-1], types, strict=True):
            assert edge["hasBCE"] == (kind != "Ibex")
            if kind == "Ibex":
                assert edge["wordBytes"] == 4 and edge["endSourceId"] == 1
        proof = (product / "Platform.lean").read_text()
        assert all(
            name in proof
            for name in ("plic_routing", "reset_handoff", "port_contract", "word_clients", "lane_strobes")
        )
    target = root / "ibex-rocket"
    before = (target / "manifest.json").read_bytes()
    for system, why in (
        ({"config": 'new WithNAdapterCores("Missing", 1)'}, "unsupported CDE mixin"),
        ({"cores": [{"generator": "Missing"}]}, "unsupported core generator"),
        ({"cores": [{"generator": "Ibex"}], "adapterParameters": {"Ibex": {}}}, "adapterParameters"),
    ):
        write(root / "bad.json", {"system": system})
        fc("elaborate", archive, "--spec", root / "bad.json", "--out", target, fail=why)
        assert (target / "manifest.json").read_bytes() == before
    # A misrouted response must fail certification even when it type checks.
    sv = target / "NativeSystem.sv"
    sv.write_text(sv.read_text().replace(".io_ready(word_0_io_ready)", ".io_ready(ready)", 1))
    bus = data(target / "fabric.json")
    try:
        native_system.certificate(target, bus["tiles"], 64 << 20, 512, [1, 0], bus["adapters"])
    except ValueError as error:
        assert "adapter wiring" in str(error), error
    else:
        raise AssertionError("accepted a miswired adapter")
    with zipfile.ZipFile(archive) as original, zipfile.ZipFile(root / "bad.fcgen", "w") as damaged:
        for key in original.namelist():
            damaged.writestr(key, original.read(key) + (b" " if key == "cpu-0.sv" else b""))
    fc("inspect-generator", root / "bad.fcgen", fail="checksum mismatch")
    assert not log.exists()
    print("PASS one archive, four products, mixed CDE and Diplomacy, ABI, corruption and routing checks")


def private(root, *, boot=False):
    # No private inputs. Stand in for an ordered vendor delivery with the
    # real public Ibex CPU and a renamed hart ID pin in the wrapper.
    local = root / "delivery"
    local.mkdir()
    ibex.build(local)
    wrapper = (HERE / "WordIbex.sv").read_text().replace("io_hartid", "hart_number")
    (local / "word.sv").write_text(wrapper)
    rtl = {
        "name": "LocalHart",
        "top": "WordIbex",
        "isa": "rv32imc",
        "bootOffset": 128,
        "rtl": ["ChipyardIbex.sv", "word.sv"],
        "pins": {"io_hartid": "hart_number"},
    }
    write(local / "cpu.json", rtl)
    shutil.copyfile(ROOT / "tests/fixtures/AdapterClient.scala", root / "AdapterClient.scala")
    module = run(root, {"sources": ["AdapterClient.scala"], "top": "AdapterClient"})
    (root / "AdapterClient.scala").unlink()
    write(
        root / "probe.json",
        {
            "name": "Probe",
            "top": "AdapterClient",
            "isa": "rv32i",
            "generator": module.name + "/generator.fcgen",
        },
    )
    opts = {"upstream": "@pinned", "cpuAdapters": ["delivery/cpu.json", "probe.json"]}
    for bad in ({"rtl": ["../secret.sv"]}, {"pins": {"io_hartid": "clock"}}):
        write(local / "cpu.json", {**rtl, **bad})
        assert not (run(root, opts, 1) / "generator.fcgen").exists()
    write(local / "cpu.json", rtl)
    (local / "word.sv").write_text(wrapper.replace("[9:0] hart_number", "[8:0] hart_number"))
    rejected = run(root, opts, 1)
    assert "incompatible CPU port io_hartid" in (rejected / "private.log").read_text()
    (local / "word.sv").write_text(wrapper)
    spec = {
        "cores": [{"generator": "LocalHart"}, {"generator": "Probe", "count": 2}],
        "adapterParameters": {"Probe": {"delay": 7}},
    }
    write(root / "first.json", {"system": spec})
    system = run(root, {**opts, "specs": ["first.json"]})
    shutil.rmtree(local)
    (root / "probe.json").unlink()
    shutil.rmtree(module)
    first = system / "product-1"
    sv = (first / "NativeSystem.sv").read_text()
    assert ".hart_number(10'd0)" in sv and sv.count("AdapterClient tile_") == 2
    assert data(first / "fabric.json")["tiles"] == ["LocalHart", "Probe", "Probe"]
    reuse = {"generator": system.name + "/generator.fcgen", "specs": ["next.json"]}
    if boot:
        # This path runs only on the public Ibex fixture, never vendor files.
        from adapter_boot import boot as simulate

        write(
            root / "next.json",
            {
                "system": {
                    "cores": [{"generator": "LocalHart"}, {"generator": "BigRocket"}],
                    "interconnect": {"portOrder": [1, 0]},
                }
            },
        )
        simulate(run(root, reuse) / "product-1", family="LocalHart")
    next_spec = {
        "config": 'new WithNAdapterCores("Probe", 1) ++ new WithNBigCores(1)',
        "adapterParameters": {"Probe": {"delay": 13}},
    }
    write(root / "next.json", {"system": next_spec})
    second = run(root, reuse) / "product-1"
    assert data(second / "fabric.json")["tiles"] == ["rocket", "Probe"]
    assert not (second / "cpu-0.sv").exists()
    assert "8'h7" in (first / "cpu-1.sv").read_text()
    assert "8'hd" in (second / "cpu-1.sv").read_text().lower()
    next_spec["adapterParameters"]["Probe"]["addressWidth"] = 31
    write(root / "next.json", {"system": next_spec})
    failed = run(root, reuse, 1)
    assert "incompatible CPU port io_address" in (failed / "private.log").read_text()
    assert not (failed / "product-1").exists()
    print("PASS local RTL and Chisel CPU descriptors, pin mapping, reuse and linked width rejection")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--boot-local", action="store_true", help="exercise the local delivery with Verilator")
    args = parser.parse_args()
    if not args.boot_local:
        with tempfile.TemporaryDirectory() as tmp:
            public(Path(tmp).resolve())
    with tempfile.TemporaryDirectory(prefix="sentinel-") as tmp:
        private(Path(tmp).resolve(), boot=args.boot_local)
