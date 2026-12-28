"""Compile a Large BOOM v3 tile against the native Chipyard fabric."""

import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TOOLS = ROOT / ".tools/cold"


def build(kind: str, work: Path, out: Path, profile="fast", *, count=1,
          upstream=ROOT / ".tools/upstream") -> dict:
    if kind != "boom3" or not 1 <= count <= 64:
        raise ValueError("Expected 1 to 64 BOOM v3 harts")
    work = work.resolve()
    work.mkdir(exist_ok=True)
    out.mkdir(exist_ok=True)
    design = work / "Design.scala"
    source = (ROOT / "cold/src/main/scala/Elaborate.scala").read_text()
    source = source.replace("import boom.v4.", "import boom.v3.")
    source = source.replace("WithNLargeBooms(64)", f"WithNLargeBooms({count})")
    source = source.replace("tiles.size == 64", f"tiles.size == {count}")
    design.write_text(source.replace("0 until 64", f"0 until {count}"))
    events, report = work / "events.fcb", out / "boom3.json"
    subprocess.run([TOOLS / "chisel", "--system-tile", upstream, design,
                    HERE / "large.json", report, events, str(count)], check=True)
    subprocess.run([TOOLS / "direct", events, profile], cwd=work, check=True)
    files = (work / "filelist.f").read_text().splitlines()
    (out / "BoomTile.sv").write_text("\n".join((work / f).read_text() for f in files))
    return json.loads(report.read_text())["design"]["boundary"]
