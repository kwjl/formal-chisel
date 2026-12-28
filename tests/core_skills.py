"""Exercise the private-core skill end to end using only public fixtures."""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RUNNER = ROOT / ".agents/skills/formal-chisel-private-core/scripts/run_private.py"
EXAMPLES = ROOT / "examples"


def run(root, job, code=0):
    (root / "job.json").write_text(json.dumps(job) if isinstance(job, dict) else job)
    before = set(root.glob("run-*"))
    # Neither inherited tool overrides nor default output roots should be used.
    env = dict(os.environ, FC_PRIVATE_ROOT=str(root), LEAN="/absent/lean",
               CIRCT_VERILOG="/absent/circt-verilog")
    result = subprocess.run([sys.executable, "-I", RUNNER], cwd=ROOT, env=env,
                            capture_output=True, text=True, timeout=120, check=False)
    assert result.returncode == code and not result.stderr, (result.returncode, result.stderr)
    assert str(root) not in result.stdout and "sentinel" not in result.stdout
    created = set(root.glob("run-*")) - before
    if code == 2:
        assert result.stdout.startswith("FAIL setup") and not created
        return
    work, = created
    assert re.fullmatch(r"run-[a-z0-9_]+", work.name)
    assert result.stdout.startswith(("PASS " if not code else "FAIL ") + work.name + " (")
    assert (work / "private.log").is_file()
    assert all(p.stat().st_mode & 0o077 == 0 for p in [work, *work.rglob("*")])
    return work


def test(root):
    files = ["RotatingXor.scala", "Lane.scala", "ProductRegister.scala",
             "products/xor-small.yaml", "products/xor-wide.json", "products/peripheral.yaml"]
    for filename in files:
        shutil.copyfile(EXAMPLES / filename, root / Path(filename).name)
    source = {"sources": files[:2], "top": "RotatingXor"}
    specs = ["xor-small.yaml", "xor-wide.json"]
    work = run(root, {**source, "specs": specs})
    for index, width in enumerate((12, 20), start=1):
        product = work / f"product-{index}"
        assert json.loads((product / "ports.json").read_text())["io_out"]["width"] == width
        assert (product / "Interface.lean").is_file()
    for filename in source["sources"]:
        (root / filename).unlink()
    reuse = {"generator": work.name + "/generator.fcgen", "specs": [specs[1]]}
    again = run(root, reuse)
    assert not (again / "generator.fcgen").exists()
    assert (work / "product-2/RotatingXor.sv").read_bytes() == (again / "product-1/RotatingXor.sv").read_bytes()
    print("PASS private module, two products and source-free archive reuse")

    device = run(root, {"sources": ["ProductRegister.scala"], "top": "ProductRegister"})
    assert not (device / "product-1").exists()
    board = run(root, {"upstream": "@pinned", "peripheral": device.name + "/generator.fcgen",
                       "specs": ["peripheral.yaml"]})
    assert (board / "product-1/NativePeripheral.sv").is_file()
    assert "ModuleInterface" in (board / "product-1/Platform.lean").read_text()
    print("PASS private peripheral with public upstream and platform proof")

    upstream = root / "fork"
    shutil.copytree(ROOT / ".tools/upstream", upstream, symlinks=True)
    graph = (ROOT / "cold/chipyard/Fabric.scala").read_text().replace("systemBus", "localBus")
    (root / "fabric.scala").write_text(graph)
    shutil.copyfile(EXAMPLES / "products/mixed.yaml", root / "mixed.yaml")
    local = {"upstream": "fork", "fabric": "fabric.scala", "specs": ["mixed.yaml"]}
    (upstream / "escape").symlink_to(root / "mixed.yaml")
    assert not (run(root, local, 1) / "generator.fcgen").exists()
    (upstream / "escape").unlink()
    mixed = run(root, local)
    fabric = json.loads((mixed / "product-1/fabric.json").read_text())
    assert fabric["edges"][-1]["source"] == "localBus.node"
    assert fabric["tiles"] == ["rocket", "rocket", "boom"]
    print("PASS local fork, internal symlinks, custom fabric and escaping link rejection")

    rtl = {"top": "Top", "rtl": ["sentinel.sv", "wrapper.sv"]}
    (root / "sentinel.sv").write_text("module sentinel_child(input logic i); endmodule\n")
    (root / "wrapper.sv").write_text("module Top(input logic i); sentinel_child c(.i(i)); endmodule\n")
    imported = run(root, rtl)
    assert not (imported / "generator.fcgen").exists() and not list(imported.rglob("*.lean"))
    missing = run(root, {**rtl, "rtl": ["wrapper.sv"]}, 1)
    assert "sentinel_child" in (missing / "private.log").read_text()
    bad = {"module": {"parameters": {"n": 3, "width": 12}, "portWidths": {"io_out": 13}}}
    (root / "sentinel.json").write_text(json.dumps(bad))
    failed = run(root, {**reuse, "specs": ["sentinel.json"]}, 1)
    assert "is false" in (failed / "private.log").read_text() and not (failed / "product-1").exists()
    print("PASS ordered RTL import, missing module and Lean failures with local-only diagnostics")

    (root / "alias.sv").symlink_to(root / "sentinel.sv")
    for value in ["alias.sv", "../sentinel.sv", str(root / "sentinel.sv")]:
        rejected = run(root, {**rtl, "rtl": [value, "wrapper.sv"]}, 1)
        assert "ValueError" in (rejected / "private.log").read_text()
    run(root, {**rtl, "specs": specs}, 1)
    run(root, '{"top":"A","top":"Top","rtl":["sentinel.sv","wrapper.sv"]}', 1)
    root.chmod(0o750)
    try:
        run(root, rtl, 2)
    finally:
        root.chmod(0o700)
    with tempfile.TemporaryDirectory(dir=ROOT) as inside:
        run(Path(inside), rtl, 2)
    print("PASS restricted permissions, location, path and schema checks")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="sentinel-") as tmp:
        test(Path(tmp).resolve())
