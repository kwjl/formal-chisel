"""Build source-derived RV32 Sodor variants on the standalone core boundary.

Specialize Sodor's legacy Scala syntax to the JVM-free Chisel frontend. The
control, decode, pipeline, memory, debug and register-file logic come from the
pinned Sodor tree. The standalone target uses SodorCSR.scala in place of the
Rocket subsystem's CSRFile and excludes simulation trace printing.
"""

import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from sources import ROOT, source

PIN = (
    "riscv-sodor",
    "ucb-bar/riscv-sodor",
    "910a2e83ce206e86372927ec3e0b8056953f7d95",
    "3fbb9144f4c2301bf20a82dd7f275dd60263c5149cac77d58ea1a0007e1dc38f",
)
TOOLS = ROOT / ".tools/cold"


def read(path: Path) -> str:
    return re.sub(r"/\*.*?\*/|//[^\n]*", "", path.read_text(), flags=re.S)


def declarations(scala: str, *names: str) -> str:
    parts = []
    for name in names:
        decl = re.search(rf"\b(?:class|trait)\s+{name}\b[^{{]*{{(.*?)^}}", scala, re.S | re.M)
        if not decl:
            raise ValueError(f"Missing Sodor declaration {name}")
        parts.append(decl[0])
    return "\n".join(parts)


def specialize_lookup(code: str, instructions: dict[str, str]) -> str:
    """Lower ListLookup's BitPat rows to priority muxes in source order."""
    table = re.search(r"val\s+csignals\s*=\s*ListLookup\(([^,]+),\s*List\(([^)]+)\),\s*Array\((.*?\))\s*\)\s*\)", code, re.S)
    if not table:
        raise ValueError("Missing Sodor ListLookup")
    key, default, rows = table.groups()
    defaults = default.split(",")
    selectors = []
    columns = [[] for _ in defaults]
    row = re.compile(r"\s*(\w+)\s*->\s*List\(([^)]+)\)\s*(?:,|$)")
    while rows.strip():
        match = row.match(rows)
        if not match:
            raise ValueError(f"Invalid Sodor decode row {rows[:100]}")
        inst, values = match.groups()
        name = "hit_" + inst
        selectors.append(f"val {name} = {key} === {instructions[inst]}")
        for column, value in zip(columns, values.split(","), strict=True):
            column.append(f"{name} -> {value.strip()}")
        rows = rows[match.end():]
    body = code[table.end():]
    fields = []
    tail = "csignals"
    while tail != "Nil":
        binding = re.match(rf"\s*val\s+([^=]+?)\s*=\s*{tail}\b", body)
        if not binding:
            raise ValueError(f"Invalid decode binding for {tail}")
        *items, tail = re.sub(r":\s*Bool|\s|\(|\)", "", binding[1]).split("::")
        fields.extend(items)
        body = body[binding.end():]
    for field, base, entries in zip(fields, defaults, columns, strict=True):
        selectors.append(f"val {field} = MuxCase({base.strip()}, Seq({', '.join(entries)}))")
    return code[:table.start()] + "\n".join(selectors) + body


def specialize_microcode(cpu: Path, instructions: dict[str, str]) -> str:
    """Resolve Sodor microassembler labels and instruction patterns without JVM reflection."""
    micro = read(cpu / "microcode.scala").split("val codes = Array[MicroOp](", 1)[1]
    op = re.compile(r'Label\("(\w+)"\)|Signals\(Cat\(([^)]*)\)\s*,\s*"(\w+)"\)')
    if re.sub(r"[\s,]", "", op.sub("", micro)) != ")}":
        raise ValueError("Unexpected Sodor microcode syntax")
    labels, rows = {}, []
    for name, fields, target in op.findall(micro):
        if name:
            if name in labels:
                raise ValueError(f"Duplicate microcode label {name}")
            labels[name] = len(rows)
        elif len(fields.split(",")) == 16:
            rows.append((fields, target))
        else:
            raise ValueError(f"Unexpected microcode fields {fields}")
    if (len(rows) - 1).bit_length() != 8:
        raise ValueError("Expected 8-bit Sodor microcode addresses")
    rom = ",\n".join(
        f'Cat({fields}, {0 if target == "X" else labels[target]}.U(8.W))'
        for fields, target in rows
    )
    dispatch = ",\n".join(
        f"(io.dat.inst === {pattern}) -> {labels[name]}.U(8.W)"
        for name, pattern in instructions.items() if name in labels
    )
    control = read(cpu / "cpath.scala")
    start = control.index("val (label_target_map, label_sz)")
    end = control.index("val upc_state_next", start)
    code = control[:start] + f"""
  val label_sz = 8
  val rombits = Seq({rom})
  val upc_opgroup_target = MuxCase({labels["ILLEGAL"]}.U(8.W), Seq({dispatch}))
  """ + control[end:]
    code = re.sub(r'label_target_map\("(\w+)"\)', lambda m: str(labels[m[1]]), code)
    code = code.replace("Wire(UInt())", "Wire(UInt(8.W))").replace("Output(UInt())", "Output(UInt(8.W))")
    return code.replace("init = ", "").replace("label_sz.W", "8.W")


def single_port(cpu: Path) -> str:
    """Attach Sodor's alternating I/D arbiter on the shared memory port."""
    io = declarations(read(cpu / "core.scala"), "CoreIo")
    io = io.replace("val imem =", "val mem =")
    io = re.sub(r"(?m)^\s*val dmem = .*", "", io)
    return read(cpu / "arbiter.scala") + "\n" + io.replace("CoreIo", "SingleIo") + """
class Sodor3Single extends Module {
  val io = IO(new SingleIo())
  val core = Module(new Core())
  val arb = Module(new SodorMemArbiter())
  arb.io.imem <> core.io.imem
  arb.io.dmem <> core.io.dmem
  io.mem <> arb.io.mem
  core.io.ddpath <> io.ddpath
  core.io.dcpath <> io.dcpath
  core.io.interrupt := io.interrupt
  core.io.hartid := io.hartid
  core.io.reset_vector := io.reset_vector
}
"""


def specialize_stage3(cpu: Path, constants: dict[str, str], datapath: str) -> tuple[str, str, str]:
    """Adapt the 32-bit ALU helpers and synchronous instruction and data ports."""
    defs, alu = read(cpu / "alu.scala").split("import ALU._")
    constants.update(re.findall(r"\bval\s+([A-Z0-9_]+)\s*=\s*([^\n;]+)", defs))
    methods = defs[defs.index("def isSub"):defs.rindex("}")]
    methods += "\n def Reverse(x: UInt) = Cat((0 until 32).map(i => x(i)))\n"
    alu = alu.replace("-io.in2,", "0.U - io.in2,")
    frontend = read(cpu / "frontend.scala")
    # With a synchronous memory, the first accepted request after
    # reset (or a shared-port data grant) need not coincide with an
    # instruction response. Advance the PC on the request handshake.
    start = frontend.index("val if_reg_pc_responded")
    end = frontend.index("io.imem.req.bits.addr", start)
    frontend = frontend[:start] + """
   when (io.imem.req.fire) {
      if_reg_pc := if_pc_next
      if_redirected := false.B
   }
   """ + frontend[end:]
    alu = alu.replace("val msb =", methods + "\n  val msb =")
    # EX can still hold a store when a WB trap kills it. In particular
    # ECALL followed by SW must enter mtvec without committing the SW.
    # Use the registered command. A guard on exe_kill here would form
    # a combinational loop through wb_dmiss_stall and csr.io.rw.cmd.
    datapath, count = re.subn(
        r"(?m)(io\.dmem\.req\.valid\s*:=\s*[^\n]+)", r"\1 && wb_reg_ctrl.csr_cmd =/= CSR.I", datapath
    )
    if count != 1:
        raise ValueError("Expected the Sodor3 memory request expression")
    return alu, frontend, datapath


def core_name(stages: int, ports: int = 2) -> str:
    if stages not in (0, 1, 2, 3, 5):
        raise ValueError(f"Unsupported Sodor stage count {stages}")
    if ports == 1 and stages == 3:
        return "Sodor3Single"
    if ports != 2 and not (stages == 0 and ports == 1):
        raise ValueError("Single-port arbitration is specific to Sodor stage 3")
    return f"Sodor{stages}Stage" if stages else "SodorUCode"


def generator(root: Path, stages: int, ports: int = 2) -> str:
    """Specialize the pinned Chisel sources and retain the core's own control and datapath."""
    top = core_name(stages, ports)
    source_dir = root / "src/main/scala/sodor"
    common = source_dir / "common"
    cpu = source_dir / (f"rv32_{stages}stage" if stages else "rv32_ucode")
    config = read(common / "sodor_tile.scala")
    if not re.search(r"xprlen:\s*Int\s*=\s*32\b", config) or not re.search(r"nPerfCounters:\s*Int\s*=\s*0\b", config):
        raise ValueError("Expected Sodor RV32 core without extra performance counters")
    memory = read(common / "memory.scala")
    const = read(cpu / "consts.scala") + read(common / "consts.scala") + declarations(memory, "MemoryOpConstants")
    constants = dict(re.findall(r"\bval\s+([A-Z0-9_]+)\s*=\s*([^\n;]+)", const))
    instructions = dict(re.findall(r'\bdef\s+(\w+)\s*=\s*(BitPat\("b[01?]{32}"\))', read(common / "instructions.scala")))
    rocket = ROOT / ".tools/upstream/rocket-chip/src/main/scala/rocket"
    commands = read(rocket / "CSR.scala").split("object CSR\n", 1)[1].split("def maskCmd", 1)[0]
    causes = read(rocket / "Instructions.scala").split("object Causes {", 1)[1].split("}", 1)[0]
    for key, value in re.findall(r"(?:def|val)\s+(\w+)\s*=\s*(\S+)", commands):
        constants["CSR." + key] = value
    for key, value in re.findall(r"val\s+(\w+)\s*=\s*(0x[0-9a-fA-F]+)", causes):
        constants["Causes." + key] = str(int(value, 0))
    blocks = [
        declarations(memory, "MemPortIo", "MemReq", "MemResp"),
        declarations(read(common / "debug.scala"), "DebugCPath", "DebugDPath"),
        Path(__file__).with_name("SodorCSR.scala").read_text(),
        specialize_lookup(read(cpu / "cpath.scala"), instructions) if stages else specialize_microcode(cpu, instructions),
    ]
    if stages == 5:
        blocks.append(read(cpu / "regfile.scala"))
    # Exclude trailing cycle tracing and commit log instrumentation.
    datapath, sep, _ = read(cpu / "dpath.scala").partition('printf("Cyc=')
    if not sep or datapath.count("{") - datapath.count("}") != 1:
        raise ValueError("Unexpected tracing section in Sodor DatPath")
    if stages == 3:
        alu, frontend, datapath = specialize_stage3(cpu, constants, datapath)
        blocks.extend([alu, frontend])
    # UCode accepts interrupts only at FETCH. At that point its PC already
    # points at the next instruction, unlike a synchronous trap within a uop.
    if not stages:
        datapath = datapath.replace(
            "regfile(PC_IDX) - 4.U", "Mux(io.ctl.upc_is_fetch, regfile(PC_IDX), regfile(PC_IDX) - 4.U)"
        )
    boundary = "true.B" if stages else "io.ctl.upc_is_fetch"
    datapath += "\n  csr.io.interruptible := " + boundary
    blocks.extend([datapath + "\n}", read(cpu / "core.scala")])
    if top == "Sodor3Single":
        blocks.append(single_port(cpu))
    text = "\n".join(blocks)
    text = re.sub(r"(?m)^\s*(?:package|import) [^\n]*", "", text)
    text = re.sub(r"\(implicit val [^)]*\)", "", text)
    text = text.replace("extends AbstractCore", "extends Module")
    text = text.replace("conf.xprlen", "32").replace("conf.ports", str(ports))
    text = text.replace("Input(UInt())", "Input(UInt(32.W))")
    text = text.replace("new CSRFile(perfEventSets=CSREvents.events)", "new SodorCSR")
    text = text.replace("csr.io.counters.foreach(_.inc := false.B)", "")
    text = re.sub(r"\b(?:Causes\.\w+|CSR\.\w+|[A-Z][A-Z0-9_]*)\b", lambda m: constants.get(m[0], m[0]).strip(), text)
    text = text.replace(".U(SZ.W)", ".U(" + constants["CSR.SZ"] + ".W)")
    text = re.sub(r'"b([01]+)"\.asUInt', lambda m: str(int(m[1], 2)) + ".U", text)
    text = re.sub(r"\b(\d+)\.asUInt\(", r"\1.U(", text)
    text = re.sub(r"\b0x([0-9a-fA-F]+)", lambda m: str(int(m[0], 16)), text)
    text = re.sub(r'"h([0-9a-f]+)"\.asUInt', lambda m: str(int(m[1], 16)) + ".U", text)
    text = text.replace("((1<<12)-1).asUInt", "4095.U").replace(".asUInt.apply(", ".asUInt(")
    return re.sub(r"\bCore\b", core_name(stages), text)


def build(out: Path, stages: int = 1, ports: int = 2, *, profile: str = "fast") -> str:
    """Emit a standalone core and filelist.f with the selected native CIRCT profile.

    Set stages=0 for the microcoded core (always one memory port). Set
    stages=3, ports=1 to insert the upstream instruction/data arbiter.
    The 3-stage variants use synchronous single-cycle memory. The other
    cores expect an asynchronous response.
    """
    if profile not in {"fast", "icarus"}:
        raise ValueError(f"Invalid native CIRCT profile {profile}")
    top = core_name(stages, ports)
    root = source(*PIN)
    out.mkdir(parents=True, exist_ok=True)
    util = ROOT / ".tools/upstream/chisel/src/chisel3/util"
    with tempfile.TemporaryDirectory() as tmp:
        scala = Path(tmp) / f"{top}.scala"
        events = Path(tmp) / f"{top}.fcb"
        scala.write_text(generator(root, stages, ports))
        subprocess.run([
            TOOLS / "chisel", "--generate", events, top, scala,
            util / "Counter.scala", util / "Decoupled.scala",
        ], check=True)
        subprocess.run([TOOLS / "direct", events, profile], cwd=out, check=True)
    shutil.copyfile(root / "LICENSE", out / "LICENSE.sodor")
    return top


def proof(out: Path) -> str:
    """Prove alignment for all trap/return address writes in the emitted CSR."""
    rtl = (out / "SodorCSR.sv").read_text()
    # Collect every possible non-hold assignment. Model the write enables
    # and the high address bits as unconstrained inputs to the invariant.
    vec = re.findall(r"\bmtvec\s*<=\s*([^;]+);", rtl)
    epc = re.findall(r"\bmepc\s*<=\s*([^;]+);", rtl)
    if (len(vec) != 2 or len(epc) != 3 or vec[0] != "32'h0" or epc[0] != vec[0]
            or vec[1] != epc[2] or not re.fullmatch(r"_GEN_\d+", vec[1])
            or not re.search(r"assign io_evec = [^;?]+\? mepc : mtvec;", rtl)):
        raise ValueError("Unexpected Sodor trap/return assignment")
    write, = re.findall(rf"\b{vec[1]} = \{{\w+\[31:2\], 2'h([0-3])\}};", rtl)
    trap = re.fullmatch(r"\{io_pc\[31:2\], 2'h([0-3])\}", epc[1])
    if not trap:
        raise ValueError("Unexpected Sodor exception PC")
    return f"""import Std.Tactic.BVDecide
namespace Sodor

def aligned (a : BitVec 32) : Prop := a &&& 3 = 0

theorem reset : aligned 0 := by rfl

theorem step (old : BitVec 32) (pc data : BitVec 30)
    (takeTrap write : Bool) (h : aligned old) :
    aligned (if takeTrap then pc ++ ({trap[1]} : BitVec 2)
             else if write then data ++ ({write} : BitVec 2) else old) := by
  unfold aligned at *
  bv_decide

theorem redirect (mepc mtvec : BitVec 32) (ret : Bool)
    (a : aligned mepc) (b : aligned mtvec) :
    aligned (if ret then mepc else mtvec) := by
  cases ret <;> simp [a, b]

end Sodor
"""
