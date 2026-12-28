"""Exercise the private runner's coherent and AXI4 CPU paths with public RTL."""

import shutil
import tempfile
from pathlib import Path

from core_skills import run
from generator_adapters import HERE, data, ibex, write


def delivery(root, core, desc, *units):
    # Stage an ordered local delivery. Only this fixture preparation uses
    # public pins. The private runner receives ordinary local files.
    folder = root / desc["name"]
    folder.mkdir()
    files = [core.build(folder) + ".sv"]
    if desc["protocol"] == "axi4":
        # A fixed local delivery retains its cache settings in every product.
        # Prepare it for shared memory before handing it to the private runner.
        unit = folder / files[0]
        core.specialize(unit, unit, 256 << 20, cache=False)
    for name in units:
        source = (HERE / name).read_text()
        if name == units[-1]:
            for canonical, vendor in desc["pins"].items():
                assert canonical in source
                source = source.replace(canonical, vendor)
        (folder / name).write_text(source)
        files.append(name)
    path = folder / "cpu.json"
    write(path, {**desc, "rtl": files})
    return path


def check_product(product, families, order, depth):
    fabric = data(product / "fabric.json")
    pins = data(product / "cpu-ports.json")
    sv = (product / "NativeSystem.sv").read_text()
    cfg = data(product / "cde.json")["resolved"]
    params = {p["tileParams"]["tileId"]: p["tileParams"] for p in cfg["tiles"]}
    assert data(product / "manifest.json")["lean"] == ["Platform.lean"]
    proof = (product / "Platform.lean").read_text()
    for name in ("port_contract", "coherent_clients", "axi_clients", "source_tags", "axi_strobes"):
        assert f"theorem {name}" in proof
    assert fabric["tiles"] == families and cfg["numTiles"] == len(families)
    assert fabric["hasBCE"] == ("LocalCache" in families)
    assert set(pins) == set(families) == set(fabric["adapters"])
    assert sv.count("NativeAXI4TL #(") == families.count("LocalAxi")
    assert not (product / "NativeWordTL.sv").exists()
    supervisor = "".join("1" if name == "LocalAxi" else "0" for name in reversed(families))
    assert f".SUPERVISOR_MASK({len(families)}'b{supervisor})" in sv
    if "LocalCache" in families:
        probe = 2 << (4 * order.index(families.index("LocalCache")))
        assert f".PROBE_SOURCES({4 * len(families)}'h{probe:x})" in sv
    ranges = set()
    for i, family in enumerate(families):
        edge = fabric["edges"][i]
        slot = order.index(i)
        assert params[i]["name"] == family and edge["sinkPort"] == slot
        for k in ("protocol", "endSourceId", "idBits", "probeSource", "wordBytes", "beatBytes"):
            assert params[i][k] == edge[k]
        start = edge["sourceOffset"]
        ids = range(start, start + edge["endSourceId"])
        assert ranges.isdisjoint(ids) and ids.stop <= fabric["endSourceId"]
        ranges.update(ids)
        if family == "LocalCache":
            assert edge["protocol"] == "tlc" and edge["hasBCE"] and edge["probeBytes"] == 64
            assert edge["probeSource"] == 2 and edge["endSourceId"] == 3 and edge["sourceBits"] == 2
            assert pins[family]["io_tl_c_bits_source"] == {"width": 2, "direction": "output"}
            assert f".request_valid(auto_buffer_out_a_valid[{slot}])" in sv
            assert f".release_source(auto_buffer_out_c_bits_source[{slot}][1:0])" in sv
        else:
            assert edge["protocol"] == "axi4" and not edge["hasBCE"] and not edge["probeBytes"]
            assert edge["idBits"] == 4 and edge["wordBytes"] == 8 and edge["endSourceId"] == depth
            assert pins[family]["io_axi_rid"] == {"width": 4, "direction": "input"}
            assert pins[family]["io_axi_wdata"] == {"width": 64, "direction": "output"}
            assert f".read_tag(axi4_{i}_io_axi_arid)" in sv
            assert f".response_tag(axi4_{i}_io_axi_rid)" in sv
            assert f"NativeAXI4TL #(.ID_BITS(4), .DEPTH({depth})) bridge_{i}" in sv


def test(root):
    import cva6

    cache = delivery(
        root,
        ibex,
        {
            "name": "LocalCache",
            "top": "TLCIbex",
            "isa": "rv32imc",
            "bootOffset": 128,
            "protocol": "tilelink-c",
            "endSourceId": 3,
            "probeSource": 2,
            "pins": {"io_tl_a_valid": "request_valid", "io_tl_c_bits_source": "release_source"},
        },
        "WordIbex.sv",
        "TLCIbex.sv",
    )
    axi = delivery(
        root,
        cva6,
        {
            "name": "LocalAxi",
            "top": "AxiCVA6",
            "isa": "rv64imafdc",
            "supervisor": True,
            "protocol": "axi4",
            "idBits": 4,
            "depth": 2,
            "pins": {"io_axi_arid": "read_tag", "io_axi_rid": "response_tag"},
        },
        "AxiCVA6.sv",
    )
    for path, patch, reason in (
        (cache, {"probeSource": 3}, "probeSource"),
        (cache, {"endSourceId": 5}, "incompatible CPU port io_tl_"),
        (axi, {"depth": 3}, "AXI4 depth"),
        (axi, {"idBits": 3}, "incompatible CPU port io_axi_"),
    ):
        original = data(path)
        write(path, {**original, **patch})
        failed = run(root, {"upstream": "@pinned", "cpuAdapters": [str(path.relative_to(root))]}, 1)
        assert not (failed / "generator.fcgen").exists()
        assert reason in (failed / "private.log").read_text()
        write(path, original)

    first = ["LocalAxi", "LocalCache"]
    write(
        root / "mixed.json",
        {
            "system": {
                "cores": [{"generator": name} for name in first],
                "interconnect": {"portOrder": [1, 0]},
            }
        },
    )
    system = run(
        root,
        {
            "upstream": "@pinned",
            "cpuAdapters": [str(p.relative_to(root)) for p in (cache, axi)],
            "specs": ["mixed.json"],
        },
    )
    check_product(system / "product-1", first, [1, 0], 2)
    for path in (cache, axi):
        shutil.rmtree(path.parent)

    # The same archive binds multiple harts and a new bridge depth without
    # the original delivery. A subsequent spec recovers the default depth.
    archive = system.name + "/generator.fcgen"
    write(
        root / "deeper.json",
        {
            "system": {
                "config": 'new WithNAdapterCores("LocalAxi", 2) ++ new WithNAdapterCores("LocalCache", 1)',
                "interconnect": {"portOrder": [1, 0, 2]},
                "axiDepths": {"LocalAxi": 8},
            }
        },
    )
    only = {"cores": [{"generator": "LocalAxi"}]}
    write(root / "axi.json", {"system": only})
    again = run(root, {"generator": archive, "specs": ["deeper.json", "axi.json"]})
    assert not (again / "generator.fcgen").exists()
    check_product(again / "product-1", ["LocalCache", "LocalAxi", "LocalAxi"], [1, 0, 2], 8)
    check_product(again / "product-2", ["LocalAxi"], [0], 2)
    for depths, reason in (({"LocalAxi": 5}, "AXI4 depth"), ({"LocalCache": 4}, "axiDepths")):
        write(root / "bad.json", {"system": {**only, "axiDepths": depths}})
        failed = run(root, {"generator": archive, "specs": ["bad.json"]}, 1)
        assert reason in (failed / "private.log").read_text() and not (failed / "product-1").exists()
    write(
        root / "bad.json", {"system": {"cores": [{"generator": "LocalCache"}], "axiDepths": {"LocalAxi": 4}}}
    )
    unused = run(root, {"generator": archive, "specs": ["bad.json"]}, 1)
    assert "axiDepths" in (unused / "private.log").read_text() and not (unused / "product-1").exists()
    print("PASS local TL-C and AXI4 deliveries, renamed pins, source-free depth changes and invalid inputs")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="sentinel-") as tmp:
        test(Path(tmp).resolve())
