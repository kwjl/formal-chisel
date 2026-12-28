"""Package the IbexConfig CPU with its real Chipyard black-box parameters."""

import re
import shutil
from pathlib import Path

from sources import source

# generators/ibex and its src/main/resources/vsrc/ibex submodule.
WRAPPER = (
    "ibex-wrapper", "ucb-bar/ibex-wrapper", "5129576841529ee5581e038e0678de972baf1e76",
    "f1b16fc3bbfa28a5291860d83c47f6dfc719944d2cc632091e625a53e809004d",
)
IBEX = (
    "ibex", "lowRISC/ibex", "48f11c673348908c37d3eaa9bd1cd0a5b5c69253",
    "1e699d014aafffc9e7b83854de21a74bfb1d0816a5d1484c76d150b19e86957f",
)


def parameters(scala: Path) -> dict[str, int]:
    """Resolve the pinned IbexCoreParams literals and string-to-enum conversions."""
    tile = (scala / "IbexTile.scala").read_text()
    box = (scala / "IbexCoreBlackbox.scala").read_text()
    defaults = tile.split("case class IbexCoreParams(", 1)[1].split(") extends CoreParams", 1)[0]
    values = dict(re.findall(r"val (\w+): (?:Int|String) = ([^,\s]+)", defaults))
    arguments = tile.split("new IbexCoreBlackbox(", 1)[1].split("))", 1)[0]
    args = dict(re.findall(r"(\w+)\s*=\s*([\w.]+)", arguments))
    params = {}
    for name, arg in re.findall(r'"(\w+)"\s*->\s*IntParam\((\w+)\)', box):
        expr = args[arg]
        if expr.endswith(".get"):
            # e.g. rv32mInt.get selects RV32MFast in the tile's match table.
            table = tile.split(f"val {expr[:-4]}:", 1)[1].split("}", 1)[0]
            field = table.split("outer.ibexParams.core.", 1)[1].split()[0]
            cases = dict(re.findall(r'case (".*?") => Some\((\d+)\)', table))
            params[name] = int(cases[values[field]])
        else:
            params[name] = int(values[expr.removeprefix("outer.ibexParams.core.")], 0)
    return params


def raw_rtl(destination: Path) -> None:
    """Prepare the unconfigured black box for Chisel to instantiate."""
    wrapper = source(*WRAPPER)
    core = source(*IBEX)
    main = wrapper / "src/main"
    vsrc = main / "resources/vsrc"
    makefile = (vsrc / "Makefile").read_text()
    # Use the wrapper's source order and include paths. Expanding includes in
    # place preserves guards, source notices and the conditional FPGA branches.
    files = re.findall(r"\$\(ibex_dir\)/(\S+\.sv)\b", makefile)
    dirs = makefile.split("INC_DIR_NAMES ?=", 1)[1].splitlines()[0].split()
    if "rtl/ibex_core.sv" not in files or "rtl/ibex_top.sv" not in files:
        raise ValueError("Missing Ibex RTL in wrapper Makefile")

    def expand(path: Path) -> str:
        def include(match):
            candidates = [core / d / match[1] for d in dirs if (core / d / match[1]).is_file()]
            if len(candidates) != 1:
                raise ValueError(f"Missing or ambiguous Ibex include {match[1]}")
            return expand(candidates[0])

        return re.sub(r'^[ \t]*`include +"([^"]+)"', include, path.read_text(), flags=re.M)

    sv = (vsrc / "IbexCoreBlackbox.sv").read_text()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("w") as f:
        f.write("`ifndef VERILATOR\n`define VERILATOR\n`define FC_IBEX_UNDEF_VERILATOR\n`endif\n")
        for file in files:
            f.write(expand(core / file) + "\n")
        f.write(sv)
        f.write("\n`ifdef FC_IBEX_UNDEF_VERILATOR\n`undef VERILATOR\n`undef FC_IBEX_UNDEF_VERILATOR\n`endif\n")


def build(out: Path) -> str:
    """Emit one relocatable SV compilation unit with a configured, flat CPU top."""
    wrapper = source(*WRAPPER)
    core = source(*IBEX)
    main = wrapper / "src/main"
    sv = (main / "resources/vsrc/IbexCoreBlackbox.sv").read_text()
    params = parameters(main / "scala")
    header, ports = sv.split(")\n(", 1)
    names = re.findall(r"parameter (?:\[31:0\] )?(\w+) =", header)
    if not names or params.keys() != set(names):
        raise ValueError("Ibex Scala parameter map and SystemVerilog declaration disagree")
    # Keep the original black box. Its SV defaults differ from what the Scala
    # tile passes, including the PMP region count and the debug addresses.
    bindings = ",\n".join(f"    .{name}({params[name]})" for name in names)
    top = "ChipyardIbex"
    destination = out / f"{top}.sv"
    raw_rtl(destination)
    with destination.open("a") as f:
        f.write(f"\nmodule {top}({ports.split(');', 1)[0]});\n")
        f.write(f"  IbexCoreBlackbox #(\n{bindings}\n  ) cpu (.*);\nendmodule\n")
    (out / "filelist.f").write_text(f"{top}.sv\n")
    shutil.copyfile(wrapper / "LICENSE", out / "LICENSE.wrapper")
    shutil.copyfile(core / "LICENSE", out / "LICENSE.ibex")
    shutil.copyfile(core / "CREDITS.md", out / "CREDITS.md")
    return top


def proof(out: Path) -> str:
    """Check the reset and interrupt PC selectors in the assembled Ibex core."""
    rtl = " ".join((out / "ChipyardIbex.sv").read_text().split())
    offset, = re.findall(r"PC_BOOT: fetch_addr_n = \{ boot_addr_i\[31:8\], 8'h([\da-fA-F]{2}) \};", rtl)
    if ("EXC_PC_IRQ: exc_pc = { csr_mtvec_i[31:8], 1'b0, irq_id[4:0], 2'b00 };" not in rtl or
            "mtvec_d = csr_mtvec_init_i ? {boot_addr_i[31:8], 6'b0, 2'b01}" not in rtl):
        raise ValueError("Unexpected Ibex initial interrupt vector mapping")
    return f"""import Std.Tactic.BVDecide
namespace Ibex

def resetPC (page : BitVec 24) := page ++ (0x{offset} : BitVec 8)
def irqPC (page : BitVec 24) (id : BitVec 5) :=
  page ++ (0 : BitVec 1) ++ id ++ (0 : BitVec 2)

theorem vectors_before_reset (page : BitVec 24) (id : BitVec 5) :
    irqPC page id < resetPC page ∧
    resetPC page = (page ++ (0 : BitVec 8)) + 128 := by
  simp only [irqPC, resetPC]
  constructor <;> bv_decide

end Ibex
"""
