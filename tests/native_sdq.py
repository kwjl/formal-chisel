"""Compare the complete store data queue RAMs in two split BOOM exports."""

import argparse
import shutil
import tempfile
from pathlib import Path

from native_hw import hw_equiv, lean


HARNESS = """module SDQ(input clock, input [4:0] raddr, waddr, input we,
                  input [63:0] wdata, output [63:0] rdata);
  sdq_17x64 store(.R0_clk(clock), .R0_en(1'b1), .R0_addr(raddr), .R0_data(rdata),
                 .W0_clk(clock), .W0_en(we), .W0_addr(waddr), .W0_data(wdata));
endmodule
"""


def compare_sdq(native: Path, reference: Path, out: Path):
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for source, name in ((native, "hw"), (reference, "release")):
            folder = work / name
            folder.mkdir()
            ram = "sdq_17x64.sv"
            assert ram in (source / "filelist.f").read_text().splitlines()
            shutil.copyfile(source / ram, folder / ram)
            (folder / "SDQ.sv").write_text(HARNESS)
            (folder / "filelist.f").write_text(f"{ram}\nSDQ.sv\n")
        hw_equiv.prove(work / "hw", work / "release", "SDQ", out, lean)
    code = (out / "HWEquiv.lean").read_text()
    assert '["store.mem", 1088]' in code and "theorem trace" in code
    assert "BitVec.ofNat 5 17" in code
    print("PASS BOOM sdq_17x64 RAM, 1,088 state bits and arbitrary finite traces", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    compare_sdq(args.native, args.reference, args.out)
