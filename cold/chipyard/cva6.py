"""Build the parameterized Chipyard CVA6 black box and all its RTL dependencies."""

import re
import shutil
from pathlib import Path

from sources import source

# Chipyard generators/cva6, its core gitlink, then the RTL gitlinks used by
# the wrapper Makefile. FPnew's divider is itself a nested submodule.
WRAPPER = (
    "cva6-wrapper", "ucb-bar/cva6-wrapper", "187ed3cd126c68659f446c963599525c2bf58420",
    "594f9646350220ba5e604bc503a157fc980c93ce1fe0916c8dcd2d28c3955f10",
)
CVA6 = (
    "cva6", "openhwgroup/cva6", "6000e32b4181304901adc4c8d72870ebc94473a5",
    "813a875faf9dd50dbd559af92527e6cd6693f1a4111bec343a78936176a57465",
)
DEPS = {
    "axi": (
        "cva6-axi", "pulp-platform/axi", "3f5d5b540a6403c5c611e507a14e99d9e7f22edf",
        "42bedd7978baef6f6c01f17ebabf0623d37c4eb9db6efb664ed450d4131e9237",
    ),
    "axi_riscv_atomics": (
        "cva6-axi_riscv_atomics", "pulp-platform/axi_riscv_atomics", "550881f12e22dfae405612fc1df6368f4c003e68",
        "7cce93d766c57950c672fbf2d1c98992638f55ab33f087034f0bc45e39e1ad25",
    ),
    "common_cells": (
        "cva6-common_cells", "pulp-platform/common_cells", "b2a4b2d3decdfc152ad9b4564a48ed3b2649fd6c",
        "9825fa1da16e1469a4080628766e3c8b35ee0c11d0f862461117e61d7082b4a1",
    ),
    "fpga-support": (
        "cva6-fpga-support", "pulp-platform/fpga-support", "a3ba269c0fc6cfcee6f81e5d9af018a08e479d2b",
        "82685ec75c4042202b966a0a24c9767b7062040b136d8e66776d6985cc74cbc6",
    ),
    "fpu": (
        "cva6-fpu", "pulp-platform/fpnew", "79f75e0a0fdab6ebc3840a14077c39f4934321fe",
        "060939ea2f570802b05d6caa78b1dde880abd8e8d85ebbc543c77a8efdc01c74",
    ),
    "fpu_div_sqrt_mvp": (
        "cva6-fpu_div_sqrt_mvp", "pulp-platform/fpu_div_sqrt_mvp", "83a601f97934ed5e06d737b9c80d98b08867c5fa",
        "fd81d61986169698d83bd85432349051bfa70968bee3fae8fb6cda8fdca6a9fc",
    ),
    "register_interface": (
        "cva6-register_interface", "pulp-platform/register_interface", "d8aeccc65fdbbb30ef9dd28e065c2947a2396eab",
        "2180a44b30332a46e6e2227a683751b2f937e9dc93b3f58955efe019b814b5b7",
    ),
    "riscv-dbg": (
        "cva6-riscv-dbg", "pulp-platform/riscv-dbg", "6d768ac6371356b6e382c01ae7d860dd3e45248b",
        "b9effaa0e8e72d5b087d1ebb2e1f81a2b71d52da6d4b667c233cea3ab3b79348",
    ),
}


def parameters(scala: Path) -> dict[str, int]:
    """Resolve the RV64 tile defaults at the Chipyard memory and boot ROM boundary."""
    tile = (scala / "CVA6Tile.scala").read_text()
    core = tile.split("case class CVA6CoreParams(", 1)[1].split(") extends CoreParams", 1)[0]
    values = dict(re.findall(r"(\w+): Int = (\d+)", core))
    values.update(re.findall(r"val (idBits|sourceBits|retireWidth)(?:: Int)? = (\d+)", tile))
    mixins = (scala / "ConfigMixins.scala").read_text().split("class WithNCVA6Cores(", 1)[1]
    beat_bytes = int(re.search(r"copy\(beatBytes = (\d+)\)", mixins)[1])
    xlen = int(values["xLen"])
    if xlen != 64 or beat_bytes != 8:
        raise ValueError("CVA6 requires RV64 and an eight-byte system bus")
    # Rocket TracedInstruction with Sv39 and no write data, plus two legacy
    # clock/reset bits per instruction. The wrapper ties off disabled trace.
    trace_bits = 1 + 40 + 32 + 3 + 1 + 1 + xlen + 40 + 2
    params = {
        "XLEN": xlen,
        "TRACEPORT_SZ": int(values["retireWidth"]) * trace_bits,
        "RAS_ENTRIES": int(values["rasEntries"]),
        "BTB_ENTRIES": int(values["btbEntries"]),
        "BHT_ENTRIES": int(values["bhtEntries"]),
        "PMP_ENTRIES": int(values["pmpEntries"]),
        "AXI_ADDRESS_WIDTH": 64,
        "AXI_DATA_WIDTH": beat_bytes * 8,
        "AXI_USER_WIDTH": int(values["sourceBits"]),
        "AXI_ID_WIDTH": int(values["idBits"]),
        "DEBUG_BASE": 0,
    }
    params.update(_regions(0x10000000, True))
    return params


def _regions(memory: int, cache: bool) -> dict[str, int]:
    """Program CVA6TileModuleImp's execute regions and optional private caches."""
    if not (1 << 20) <= memory <= (1 << 30) or memory & (memory - 1):
        raise ValueError("CVA6 requires power-of-two RAM from 1 MiB to 1 GiB")
    base = 0x80000000
    tohost, end_host = 0x80001000, 0x80001080
    regions = {
        "EXEC": [(base, memory), (0x10000, 0x10000), (0, 0x1000)],
        "CACHE": [(end_host, base + memory - end_host), (base, tohost - base)],
    }
    params = {}
    for kind, ranges in regions.items():
        # An unsnooped AXI master in a shared system requires cache=False.
        # The coherent preset has a separate invalidation port and keeps
        # these regions enabled even when several harts share the fabric.
        params[f"{kind}_REG_CNT"] = 0 if kind == "CACHE" and not cache else 5
        for i, (addr, length) in enumerate(ranges + [(0, 0)] * (5 - len(ranges))):
            params[f"{kind}_REG_BASE_{i}"] = addr
            params[f"{kind}_REG_SZ_{i}"] = length
    return params


TOP = "ChipyardCVA6"


def _configured(sv: str, params: dict[str, int]) -> str:
    header, body = sv.split(")\n(\n", 1)
    if set(re.findall(r"(\w+) = 0\s*,", header + ",")) != params.keys():
        raise ValueError("CVA6 black-box parameter list changed")
    ports = body.split(");", 1)[0].replace("`HARTID_LEN", "64")
    ports = re.sub(r"\b[A-Z_]+\b", lambda m: str(params[m[0]]), ports)
    bindings = ",\n".join(
        f"    .{key}(64'h{val:x})" if "_REG_" in key or key == "DEBUG_BASE" else f"    .{key}({val})"
        for key, val in params.items()
    )
    return f"\nmodule {TOP}(\n{ports});\n  CVA6CoreBlackbox #(\n{bindings}\n  ) cpu (.*);\nendmodule\n"


def _assemble(destination: Path, standalone: bool) -> None:
    """Reproduce the wrapper's ordered source list without invoking make or Verilator."""
    wrapper = source(*WRAPPER)
    core = source(*CVA6)
    deps = {name: source(*pin) for name, pin in DEPS.items()}
    main = wrapper / "src/main"
    vsrc = main / "resources/cva6/vsrc"
    makefile = (vsrc / "Makefile").read_text().replace("\\\n", " ")

    def files(group):
        for path in re.search(rf"^{group} = (.+)$", makefile, re.MULTILINE)[1].split():
            if not path.startswith("$(cva6_dir)/") or ".." in Path(path).parts:
                raise ValueError(f"Unexpected CVA6 input {path}")
            rel = Path(path.removeprefix("$(cva6_dir)/"))
            if rel.is_relative_to("src/fpu/src/fpu_div_sqrt_mvp"):
                yield deps["fpu_div_sqrt_mvp"] / rel.relative_to("src/fpu/src/fpu_div_sqrt_mvp")
            elif rel.parts[0] == "src" and rel.parts[1] in deps:
                yield deps[rel.parts[1]].joinpath(*rel.parts[2:])
            else:
                yield core / rel

    defines = ("WT_DCACHE", "DISABLE_TRACER", "SRAM_NO_INIT", "VERILATOR")
    registers = (deps["common_cells"] / "include/common_cells/registers.svh").read_text()
    sv = (vsrc / "CVA6CoreBlackbox.sv").read_text()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("w") as f:
        for flag in defines:
            f.write(f"`ifndef {flag}\n`define {flag}\n`define FC_CVA6_UNDEF_{flag}\n`endif\n")
        for file in (*files("CVA6_PKGS"), *files("CVA6_VSRCS")):
            # Match Chipyard's insert-includes.py and the two omitted
            # temporary OpenPiton headers in the pinned wrapper Makefile.
            for line in file.read_text().splitlines():
                if "l15.tmp.h" in line or "define.tmp.h" in line:
                    continue
                if line.strip() == '`include "common_cells/registers.svh"':
                    line, registers = registers, ""
                f.write(line + "\n")
        f.write(sv + "\n`undef HARTID_LEN\n")
        for flag in defines:
            f.write(f"`ifdef FC_CVA6_UNDEF_{flag}\n`undef {flag}\n`undef FC_CVA6_UNDEF_{flag}\n`endif\n")
        if not standalone:
            return
        f.write(_configured(sv, parameters(main / "scala/cva6")))
    for name, path in {"cva6": core, **deps}.items():
        for license_file in path.glob("LICENSE*"):
            if license_file.is_file():
                shutil.copyfile(license_file, destination.parent / f"{license_file.name}.{name}")


def raw_rtl(destination: Path) -> None:
    """Emit CVA6CoreBlackbox.preprocessed.sv for a non-tracing CVA6Tile."""
    _assemble(destination, standalone=False)


def build(out: Path) -> str:
    """Build the flat AXI CPU configured for the default Chipyard memory map."""
    _assemble(out / f"{TOP}.sv", standalone=True)
    (out / "filelist.f").write_text(f"{TOP}.sv\n")
    return TOP


# This public adaptation targets only the locked WT_DCACHE configuration.
# Keep it separate from build(), whose output matches the standalone source
# hierarchy. Only the coherent preset has a fabric-level atomic monitor.
_INV_PORTS = """  input wire fc_inv_valid,
  input wire [31:0] fc_inv_address,
  output wire fc_inv_ready,
"""
_INV_BINDINGS = "    .fc_inv_valid, .fc_inv_address, .fc_inv_ready,"

# Use the same RAM port as the local invalidate path. wr_cl_vld_o makes the
# read controllers replay a concurrent hit and tells the write buffer to
# recheck its cached way information. The write-through buffer retains its
# pending stores. A late fill may still satisfy its original load but cannot
# establish a stale hit after the manager grants a writer permission.
_SNOOP = """
  // Formal Chisel fabric. One 64-byte snoop spans four 16-byte cache sets.
  logic [1:0] fc_sector;
  logic [1:0] fc_gap;
  logic fc_poison;
  wire fc_idle = !flush_en && !inv_vld && !load_ack;
  wire fc_invalidate = fc_inv_valid && fc_idle && (fc_gap == 0);
  wire fc_collision = fc_inv_valid && mshr_vld_q &&
                      mshr_q.paddr[riscv::PLEN-1:6] == {{(riscv::PLEN-32){1'b0}}, fc_inv_address[31:6]};
  assign fc_inv_ready = fc_invalidate && (&fc_sector);

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      fc_sector <= '0;
      fc_gap <= '0;
      fc_poison <= 1'b0;
    end else begin
      // A local grant and tag check take two consecutive SRAM cycles.
      // Leave both available even under continuous probe traffic.
      if (fc_inv_ready) fc_gap <= 2'd2;
      else if (fc_gap != 0) fc_gap <= fc_idle ? fc_gap - 1'b1 : 2'd2;
      if (fc_invalidate) fc_sector <= fc_sector + 1'b1;
      if (mshr_allocate || load_ack) fc_poison <= 1'b0;
      else if (fc_collision) fc_poison <= 1'b1;
    end
  end
"""

# A RISC-V AMO returns its old value on R and an independent B response.
# The CPU can observe R first. Retain the B decoder's AMO/SC distinction
# until the corresponding response pops, even when AW is backpressured.
_AMO_WAIT = """
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) fc_amo_b_pending <= 1'b0;
    else if (b_pop && wr_id_out[1]) fc_amo_b_pending <= 1'b0;
    else if (axi_wr_gnt && |axi_wr_atop) fc_amo_b_pending <= 1'b1;
  end
"""


def _integrate_coherence(text: str) -> str:
    def edit(old: str, new: str, count: int = 1):
        nonlocal text
        if text.count(old) != count:
            raise ValueError(f"Unexpected coherent CVA6 source near {old!r}")
        text = text.replace(old, new)

    # Route ariane's original AWATOP and AR/AWLOCK to the platform instead
    # of completing them inside this hart's private AXI wrapper.
    first = text.index("    AXI_BUS #(", text.index("axi_master_connect i_axi_master_connect_ariane"))
    last = text.index("    // connect axi_master_bus", first)
    if "i_axi_riscv_atomics (" not in text[first:last]:
        raise ValueError("Expected a private CVA6 AXI atomic monitor")
    text = text[:first] + text[last:]
    edit("axi_slave_bus", "axi_master_bus", 2)

    # Carry the invalidation port from the generated CPU shell down to the
    # single-miss D-cache. Both ariane instances are preprocessor variants.
    for module in ("ariane", "wt_cache_subsystem", "wt_dcache", "wt_dcache_missunit"):
        header = text.index(f"module {module} import ")
        pos = text.index("\n) (\n", header) + len("\n) (\n")
        text = text[:pos] + _INV_PORTS + text[pos:]
    edit("    input clk_i,\n    input rst_ni,", _INV_PORTS + "    input clk_i,\n    input rst_ni,", 2)
    wt = "    .ArianeCfg            ( ArianeCfg     )\n  ) i_cache_subsystem (\n"
    edit(wt, wt + _INV_BINDINGS + "\n")
    for instance, count in (("i_ariane", 2), ("i_wt_dcache", 1), ("i_wt_dcache_missunit", 1)):
        pin = f") {instance} (\n"
        edit(pin, pin + _INV_BINDINGS + "\n", count)

    edit("  // cacheline write port\n  assign wr_cl_nc_o", _SNOOP + "\n  assign wr_cl_nc_o")
    for signal, value in (("wr_cl_we_o", "'1"), ("wr_cl_idx_o", "{fc_inv_address[11:6], fc_sector}")):
        pin = f"assign {signal:<16}= "
        edit(pin, pin + f"fc_invalidate ? {value} :\n                           ")
    edit("assign cl_write_en     = load_ack & ~mshr_q.nc;",
         "assign cl_write_en     = load_ack & ~mshr_q.nc & ~fc_poison & ~fc_collision;")

    # SC.W at byte offset 4 encodes its failure bit in bit 32. Preserve
    # that offset throughout a delayed response (the pinned default clears it).
    edit("\n    amo_off_d    = '0;", "\n    amo_off_d    = amo_off_q;")
    edit("logic amo_gen_r_d, amo_gen_r_q;", "logic amo_gen_r_d, amo_gen_r_q, fc_amo_b_pending;")
    edit("dcache_wr_full    |", """dcache_wr_full    |
                                (fc_amo_b_pending && dcache_data.rtype == DCACHE_ATOMIC_REQ) |""")
    edit("  logic b_full, b_empty, b_push, b_pop;", "  logic b_full, b_empty, b_push, b_pop;\n" + _AMO_WAIT)
    return text


def coherent_build(out: Path) -> str:
    """Build the snoopable write-through CVA6 with fabric-level atomics."""
    name = build(out)
    unit = out / f"{name}.sv"
    unit.write_text(_integrate_coherence(unit.read_text()))
    return name


_RULE = re.compile(r"\.((?:EXEC|CACHE)_REG_\w+)\(64'h([0-9a-f]{1,16})\)")


def _bindings(text: str) -> tuple[str, dict[str, int]]:
    rtl, shell = text.split(f"module {TOP}(")
    # The pinned Ariane functions OR together the first CNT base/size
    # comparisons. Arithmetic in range_check is unsigned and 64 bits wide.
    if "return (address >= base) && (address < (base+len));" not in rtl:
        raise ValueError("CVA6 range_check changed")
    _, args = shell.split("CVA6CoreBlackbox #(")
    args, _ = args.split(") cpu (.*);")
    pairs = _RULE.findall(args)
    params = {key: int(value, 16) for key, value in pairs}
    if len(pairs) != len(params) or params.keys() != _regions(0x10000000, True).keys():
        raise ValueError("Incomplete or duplicate CVA6 region bindings")
    return args, params


def specialize(src: Path, dest: Path, memory: int, cache: bool) -> None:
    """Rebind just the region literals of the archived default CPU shell."""
    text = src.read_text()
    args, defaults = _bindings(text)
    if defaults != _regions(0x10000000, True):
        raise ValueError("CVA6 archived region bindings changed")
    regions = _regions(memory, cache)
    updated = _RULE.sub(lambda m: f".{m[1]}(64'h{regions[m[1]]:x})", args)
    dest.write_text(text.replace(args, updated, 1))


def proof(out: Path) -> str:
    """Prove the standalone execute/cache rule sets against the default map."""
    return "import Std.Tactic.BVDecide\n" + adapter_proof(out / f"{TOP}.sv", 0x10000000, True)


def _snoop_proof(rtl: str) -> str:
    """Bind a per-MSHR model to the emitted WT invalidation and refill controls."""
    if "fc_inv_valid" not in rtl:
        return ""
    required = (
        _SNOOP,
        "DCACHE_INDEX_WIDTH = 12;",
        "DCACHE_LINE_WIDTH  = 128;",
        "assign wr_cl_we_o      = fc_invalidate ? '1 :",
        "assign cl_write_en     = load_ack & ~mshr_q.nc & ~fc_poison & ~fc_collision;",
    )
    if any(rtl.count(fragment) != 1 for fragment in required):
        raise ValueError("Unexpected CVA6 write-through snoop or fill controls")
    pattern = r"assign wr_cl_idx_o\s*= fc_invalidate \? \{fc_inv_address\[(\d+):(\d+)\], fc_sector\} :"
    ((hi, lo),) = re.findall(pattern, rtl)
    return f"""
-- A completed four-sector sweep includes the set of every byte in the
-- manager's 64-byte line. Take the actual selector from the linked CPU.
def snoopSet (addr : BitVec 32) (sector : BitVec 2) : BitVec 8 :=
  ((addr.extractLsb' {lo} {int(hi) - int(lo) + 1}) ++ sector).setWidth 8

theorem all_sectors (snoop addr : BitVec 32) (same : snoop >>> 6 = addr >>> 6) :
    let idx := addr.extractLsb' 4 8
    idx = snoopSet snoop 0 ∨ idx = snoopSet snoop 1 ∨
    idx = snoopSet snoop 2 ∨ idx = snoopSet snoop 3 := by
  simp only [snoopSet]
  bv_decide

-- Trace of fc_collision between allocation of one MSHR and its load_ack.
-- The final collision is checked combinationally even on that ack cycle.
def pending (poisoned : Bool) : List Bool → Bool
  | [] => poisoned
  | hit :: rest => pending (poisoned || hit) rest

theorem sticky (old : Bool) (hits : List Bool) :
    pending old hits = (old || hits.any id) := by
  induction hits generalizing old with
  | nil => simp [pending]
  | cons _ _ ih => simp [pending, ih, Bool.or_assoc]

theorem refill_on_ack (hits : List Bool) (now nc : Bool) :
    (!nc && !(pending false hits) && !now) = true ↔
    nc = false ∧ hits.any id = false ∧ now = false := by
  simp [sticky, and_assoc]
"""


def adapter_proof(path: Path, memory: int, cache: bool) -> str:
    """Check the selected product map and, for snoopable CPUs, WT fill controls."""
    text = path.read_text()
    _, params = _bindings(text)
    end = hex(0x80000000 + memory)

    def union(kind: str) -> str:
        count = params[f"{kind}_REG_CNT"]
        if count > 5:
            raise ValueError("CVA6 wrapper has at most five slots per region table")
        hits = []
        for i in range(count):
            base, size = (params[f"{kind}_REG_{field}_{i}"] for field in ("BASE", "SZ"))
            hits.append(f"hit a {base} {size}")
        return " ∨\n  ".join(hits) or "False"

    cache_map = f"""cacheable a ↔ (0x80000000 ≤ a ∧ a < {end}) ∧
      ¬ (0x80001000 ≤ a ∧ a < 0x80001080) := by
  simp only [cacheable, hit]
  bv_decide""" if cache else "¬ cacheable a := by simp [cacheable]"

    return f"""
namespace CVA6

def hit (a base len : BitVec 64) : Prop :=
  base ≤ a ∧ a < base + len

def executable (a : BitVec 64) : Prop :=
  {union("EXEC")}

def cacheable ({"a" if params["CACHE_REG_CNT"] else "_a"} : BitVec 64) : Prop :=
  {union("CACHE")}

theorem execute_map (a : BitVec 64) :
    executable a ↔ a < 0x1000 ∨ (0x10000 ≤ a ∧ a < 0x20000) ∨
      (0x80000000 ≤ a ∧ a < {end}) := by
  simp only [executable, hit]
  bv_decide

theorem cache_map (a : BitVec 64) : {cache_map}
{_snoop_proof(text)}
end CVA6
"""
