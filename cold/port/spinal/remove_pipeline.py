"""Drop migrated pipeline links now built by the native Scala evaluator.

Keep plugin assignments, including unnamed plugin side effects guarded by a
stage's ready condition. Do not retain the routing table or carry names into
the build. Those are recomputed from the live use sites on every elaboration.
"""

import re


def remove_pipeline(cpu):
    start = cpu.index("  when (fetch_logic_ctrls_1_up_forgetOne) {")
    end = cpu.index(
        "  TrapPlugin_logic_harts_0_trap_fsm_stateReg := TrapPlugin_logic_harts_0_trap_fsm_stateNext"
    )
    links = cpu[start:end]
    node = re.compile(r"(?:execute_ctrl|decode_ctrls_|fetch_logic_ctrls_)\d+_(?:up|down)_\w+$")
    temp = re.compile(r"when_(?:StageLink_l67_2|CtrlLink_l1(?:50|57)|DecodePipelinePlugin_l68(?:_1)?)$")

    def expand(line, i):
        return re.sub(
            r"\$\{i(?:\*(-?\d+))?([+-]\d+)?\}", lambda m: str(i * int(m[1] or 1) + int(m[2] or 0)), line
        )

    def annotated(src):
        limit = 1
        for line in src.splitlines(keepends=True):
            match = re.search(r"for i in 0 until (\d+)", line)
            if match:
                limit = int(match[1])
            sym = line.strip().removeprefix("val ").split(" ")[0]
            yield line, [expand(sym, i) for i in range(limit if "$" in sym else 1)]

    routed = set()

    def strip(text, wiring):
        result = []
        for line, keys in annotated(text):
            if wiring and " := " in line and node.fullmatch(keys[0]):
                routed.update(keys)
                continue
            if temp.fullmatch(keys[0]):
                continue
            if not wiring and (line.strip().startswith("val ") or line.endswith(" := DontCare\n")):
                if any(k in routed for k in keys):
                    if not all(k in routed for k in keys):
                        raise ValueError("Mixed plugin and pipeline loop: " + line)
                    continue
            if (
                line.strip() == "}"
                and result
                and result[-1].endswith(" {\n")
                and (wiring or "for " in result[-1])
            ):
                result.pop()
                continue
            result.append(line)
        return "".join(result)

    side_effects = strip(links, True)

    def unroll(m):
        if not any(node.fullmatch(sym) for sym in re.findall(r"val (\w+) =", expand(m[2], 0))):
            return m[0]
        return "".join(expand(m[2].replace("\n    ", "\n  ")[2:], i) for i in range(int(m[1])))

    decls = re.sub(
        r"^  for i in 0 until (\d+) \{\n(.*?)^  \}\n", unroll, cpu[:start], flags=re.MULTILINE | re.DOTALL
    )
    return strip(decls, False) + side_effects + cpu[end:]


def bind_rvc(cpu):
    for lane in range(2):
        feeder = f"AlignerPlugin_logic_feeder_lanes_{lane}"
        key = feeder + "_withRvc_dec"
        start = cpu.index(f"  val _zz_{key}_inst =")
        end = cpu.index(f"  val _zz_decode_ctrls_0_up_Decode_INSTRUCTION_SLICE_COUNT_{lane} =", start)
        cpu = cpu[:start] + cpu[end:]
        start = cpu.index(f"  {key}_inst := 0.U(32.W)")
        end = cpu.index(f"  when ({feeder}_isRvc) {{", start)
        cpu = (
            cpu[:start]
            + f"""  val rvc_{lane} = Module(RvcDecompressor)
  rvc_{lane}.clk := clk
  rvc_{lane}.reset := reset
  rvc_{lane}.instruction := bits(AlignerPlugin_logic_extractors_{lane}_ctx_instruction, 15, 0)
  {key}_inst := rvc_{lane}.inst
  {key}_illegal := rvc_{lane}.illegal
"""
            + cpu[end:]
        )
        cpu = re.sub(rf"^  _zz_{key}_inst_\d+ := .*\n", "", cpu, flags=re.MULTILINE)
    return cpu


def bind_integer(cpu):
    """Bind the four integer execution areas to the existing lane services."""
    for layer in ("early0", "late0", "early1", "late1"):
        start = rf"^  when \(eq\((execute_ctrl\d_down_){layer}_IntAluPlugin_ALU_BITWISE_CTRL"
        finish = rf"^  {layer}_ZbsPlugin_logic_wb_payload := .+?$"
        block = re.search(start + ".*?" + finish, cpu, re.DOTALL | re.MULTILINE)
        b = block[0]
        lane = "_lane" + layer[-1]
        port = layer + "_integer"
        rows = [f"  val {port} = Module(IntegerLane)", f"  {port}.clk := clk", f"  {port}.reset := reset"]

        def connect(key, value, rows=rows, port=port):
            rows.append(f"  {port}.{key} := {value}")

        def source(key, pattern, b=b, layer=layer, connect=connect):
            result = re.search(pattern, b)
            if not result:
                raise ValueError("Could not bind " + layer + "." + key)
            connect(key, result[1])

        for op in ("SRC1", "SRC2", "LESS", "ADD_SUB"):
            connect(op, block[1] + layer + "_SrcPlugin_" + op + lane)
        for op in ("RS1", "RS2"):
            connect(op, block[1] + "integer_" + op + lane)
        for plugin in re.findall(rf"^  {layer}_(\w+)Plugin_logic_wb_valid :=", b, re.MULTILINE):
            connect(plugin + "_SEL", block[1] + layer + "_" + plugin + "Plugin_SEL" + lane)
            for field in ("valid", "payload"):
                rows.append(f"  {layer}_{plugin}Plugin_logic_wb_{field} := {port}.{plugin}_{field}")
        for plugin, keys in (
            ("IntAlu", "ALU_BITWISE_CTRL ALU_ADD_SUB ALU_SLTX"),
            ("BarrelShifter", "SIGNED LEFT IS_W IS_W_RIGHT IS_UW"),
            ("ZbbCount", "FLIP INVERT MASK WORD OR"),
        ):
            for key in keys.split():
                connect(
                    plugin + "_" + key,
                    block[1] + (layer + "_" if plugin == "IntAlu" else "") + plugin + "Plugin_" + key + lane,
                )
        source("Zba_MUX", r"ZbaPlugin_logic_execute_sh_\d+ := bits\((\w+), 3, 3\)")
        source("Zba_UW", r"when \((\w+)\) \{\n    \w+_ZbaPlugin_logic_execute_rs1_at32")
        source("ZbbLogic_OP", r"when \(eq\((\w+), 0.U\(2.W\)\)\) \{\n    \w+_ZbbLogicPlugin_RESULT")
        source("Zbs_INSTRUCTION", r"when \(eq\((\w+), 0.U\(2.W\)\)\) \{\n    \w+_ZbsPlugin_RESULT")
        source("ZbbMinMax_MIN", r"ZbbMinMaxPlugin_RESULT_lane\d := mux\(xor\(\w+, (\w+)\)")
        source("ZbbRotate_LEFT", r"ZbbRotatePlugin_logic_execute_reversed := mux\((\w+),")
        source("ZbbRotate_IS_W", r"when \((\w+)\) \{\n    \w+_ZbbRotatePlugin_logic_execute_src1_at32")
        source("Zbc_FLIP", r"ZbcPlugin_logic_execute_multiplicand := mux\((\w+),")
        source("Zbc_SHIFT_RS2", r"switch_Misc_l265\w* := cat\((\w+),")
        source("Zbc_MASK_RS2", r"switch_Misc_l265\w* := cat\(\w+, (\w+)\)")
        cpu = cpu[: block.start()] + "\n".join(rows) + cpu[block.end() :]
        internal = r"(?:IntAlu|BarrelShifter|Zb\w+)Plugin"
        dead = re.compile(
            rf"(?:{layer}_{internal}_logic_(?!wb_(?:valid|payload)$)|"
            rf"(?:_zz_)?{block[1]}{layer}_{internal}_(?:MASK|MASKED|(?:SHIFT_|ALU_)?RESULT){lane}(?!_\d)|"
            rf"_zz_{layer}_ZbbRotatePlugin_logic_execute_shifted|"
            rf"_zz_{layer}_ZbbCountPlugin_logic_format_ones|"
            rf"_zz_{layer}_ZbaPlugin_logic_execute_sh_"
            + ("[2-4]$)" if layer.startswith("early") else "[3-5]$)")
        )
        switch = re.search(r"^  (switch_Misc_l265\w*) := cat", b, re.MULTILINE)[1]
        result = []
        for line in cpu.splitlines(True):
            key = line.strip().removeprefix("val ").split(" ")[0]
            if key == layer + "_ZbbCountPlugin_logic_wb_payload" and " := cat(" in line:
                continue
            if dead.match(key) and not (key.startswith("_zz_execute_ctrl") and "ZbbMinMax" in key):
                continue
            if key == switch:
                continue
            if line.strip() == "}" and result[-1].strip().startswith("for "):
                result.pop()
                continue
            result.append(line)
        cpu = "".join(result)
    return cpu


def strip_stages(cpu):
    """Remove StagePipeline connections, preserving all plugin producers."""
    cpu = cpu.replace("FpuPackerPlugin_logic_s2_mr", "FpuPackerPlugin_logic_pip_node_2_s0_VALUE_mantissa")
    intervals = [
        ("when (PrefetcherRptPlugin_logic_pip2_node_0_isReady) {", "_zz_70 := not("),
        (
            "when (FpuAddSharedPlugin_logic_pip_node_0_isReady) {",
            "FpuUnpackerPlugin_logic_unpacker_node_0_valid := FpuUnpackerPlugin",
        ),
        (
            "when (FpuPackerPlugin_logic_pip_node_0_isReady) {",
            "when (late0_BranchPlugin_logic_jumpLogic_learn_ready)",
        ),
        (
            "FpuUnpackerPlugin_logic_unpacker_node_1_valid := FpuUnpackerPlugin",
            "lane0_integer_WriteBackPlugin_logic_stages_0_hits := cat",
        ),
        (
            "PrefetcherRptPlugin_logic_pip_node_1_valid := PrefetcherRptPlugin",
            "LsuTileLinkPlugin_logic_bridge_cmdHash := bits",
        ),
    ]

    def unroll(m):
        if "_node_${" not in m[2]:
            return m[0]
        body = m[2].replace("\n    ", "\n  ")[2:]
        return "".join(
            re.sub(
                r"\$\{i(?:\*(-?\d+))?([+-]\d+)?\}",
                lambda h, i=i: str(i * int(h[1] or 1) + int(h[2] or 0)),
                body,
            )
            for i in range(int(m[1]))
        )

    cpu = re.sub(r"^  for i in 0 until (\d+) \{\n(.*?)^  \}\n", unroll, cpu, flags=re.MULTILINE | re.DOTALL)
    removed = set()
    for start, end in intervals:
        a = cpu.index("  " + start)
        b = cpu.index("  " + end, a)
        for dst in re.findall(r"^ +(\w+) :=", cpu[a:b], re.MULTILINE):
            if "_node_" not in dst and not dst.startswith("when_StageLink"):
                raise ValueError("Unexpected side effect " + dst)
            removed.add(dst)
        cpu = cpu[:a] + cpu[b:]
    return "".join(
        line
        for line in cpu.splitlines(True)
        if line.strip().removeprefix("val ").split(" ")[0] not in removed
    )


def bind_decode(cpu):
    """Recover the shared decode fields and their stage/lane endpoints."""
    assignments = dict(re.findall(r"^ +(\w+) := (?!DontCare)(.*)$", cpu, re.MULTILINE))
    widths = {k: int(w) for k, w in re.findall(r"^ +val (\w+) = (?:Wire|Reg)\(U(\d+)", cpu, re.MULTILINE)}
    dead = set()
    services = {}
    for lane in ("0", "1"):
        inst = "idecode" + lane
        module = [
            f"  val {inst} = Module(IntegerDecode)",
            f"  {inst}.clk := clk",
            f"  {inst}.reset := reset",
            f"  {inst}.instruction := execute_ctrl0_down_Decode_UOP_lane{lane}",
            f"  {inst}.layer := execute_ctrl0_down_lane{lane}_LAYER_SEL_lane{lane}",
        ]
        for kind, stage in [("early", 1), ("late", 3)]:
            layer = kind + lane
            for port, ref in re.findall(rf"^  {layer}_integer\.(\w+_\w+) := (\w+)$", cpu, re.MULTILINE):
                if port == "ADD_SUB":
                    continue
                plugin, key = port.split("_", 1)
                output = (kind + "_" if key == "SEL" else "") + port
                if ref.startswith("_zz_"):
                    tag = f"{plugin}Plugin_{key}_lane{lane}"
                    cpu = cpu.replace(
                        f"{layer}_integer.{port} := {ref}\n",
                        f"{layer}_integer.{port} := execute_ctrl{stage}_down_{tag}\n",
                    )
                    link = ref
                    while link.startswith("_zz_") and link not in dead:
                        dead.add(link)
                        link = assignments[link]
                    producer = "execute_ctrl0_down_" + tag
                    if producer not in services:
                        module.append(f"  val {producer} = Wire(U{widths[ref]})")
                        module.append(f"  {producer} := {inst}.{output}")
                else:
                    producer = ref.replace(f"execute_ctrl{stage}_down_", "execute_ctrl0_down_")
                    if producer not in assignments:
                        raise ValueError("Unknown producer " + producer)
                    cpu, n = re.subn(
                        rf"^  {producer} := (?!DontCare).*$",
                        f"  {producer} := {inst}.{output}",
                        cpu,
                        flags=re.MULTILINE,
                    )
                    if n != 1:
                        raise ValueError(f"Ambiguous decode field {producer}")
                services[producer] = port
        i = cpu.index(f"  execute_lane{lane}_logic_decoding_decodingBits := cat")
        cpu = cpu[:i] + "\n".join(module) + "\n" + cpu[i:]
    result = []
    for line in cpu.splitlines(True):
        if line.strip().removeprefix("val ").split(" ")[0] in dead:
            continue
        if (
            line.strip() == "}"
            and result[-1].strip().startswith("when (execute_ctrl")
            and result[-1].endswith("isReady) {\n")
        ):
            result.pop()
            continue
        result.append(line)
    return "".join(result)


def bind_lsu(cpu):
    start = cpu.index("  val _zz_LsuPlugin_logic_onCtrl_rva_alu_compare =")
    end = cpu.index("  val LsuPlugin_logic_onCtrl_rva_aluBuffer =", start)
    cpu = cpu[:start] + cpu[end:]
    start = cpu.index("  _zz_LsuPlugin_logic_onCtrl_rva_alu_compare := bits(")
    end = cpu.index("  when (execute_ctrl3_down_LsuPlugin_logic_preCtrl_IS_AMO_lane0)", start)
    cpu = (
        cpu[:start]
        + """  val atomic = Module(AtomicAlu)
  atomic.clk := clk
  atomic.reset := reset
  atomic.instruction := execute_ctrl3_down_Decode_UOP_lane0
  atomic.operand := execute_ctrl3_down_integer_RS2_lane0
  atomic.memory := LsuPlugin_logic_onCtrl_rva_srcBuffer
  atomic.size := execute_ctrl3_down_LsuL1_SIZE_lane0
  LsuPlugin_logic_onCtrl_rva_aluBuffer := atomic.data
"""
        + cpu[end:]
    )
    cpu = re.sub(r"^  LsuPlugin_logic_onCtrl_rva_alu_result := cat.*\n", "", cpu, flags=re.MULTILINE)
    for idx, (slots, stage, name, fields) in enumerate(
        [
            ("refill", "read", "RefillArbiter", "valid cmdSent victim priority"),
            ("writeback", "read", "VictimArbiter", "valid readCmdDone priority"),
            ("writeback", "write", "WriteArbiter", "valid victimBufferReady writeCmdDone priority"),
        ]
    ):
        base = f"LsuL1Plugin_logic_{slots}"
        prefix = f"{base}_{stage}_arbiter"
        inst = f"cacheArb{idx}"
        ports = [
            f"  val {inst} = Module({name})",
            f"  {inst}.clk := clk",
            f"  {inst}.reset := reset",
            f"  {inst}.releaseLock := 0.U(1.W)",
        ]
        for i in range(4):
            for field in fields.split():
                ports.append(f"  {inst}.slot{i}_{field} := {base}_slots_{i}_{field}")
        for key in ("oh", "hit", "sel"):
            ports.append(f"  {prefix}_{key} := {inst}.out_{key}")
        start = cpu.index("  for i in 0 until 4 {\n    " + prefix + "_slotsWithId_")
        end = cpu.index("  }\n", cpu.index(f"    {prefix}_oh := {prefix}_lock", start)) + 4
        # Downstream onMask logic also reads the decoder's one-hot bit aliases.
        aliases = cpu[
            cpu.index(f"  _zz_{prefix}_sel := bits", start) : cpu.index(f"  _zz_{prefix}_sel_3 := or", start)
        ]
        cpu = cpu[:start] + "\n".join(ports) + "\n" + aliases + cpu[end:]
        cpu = cpu.replace(f"    {prefix}_lock := 0.U(4.W)", f"    {inst}.releaseLock := 1.U(1.W)")
        cpu = re.sub(
            r"^  for i in 0 until 4 \{\n    val " + prefix + r"_slotsWithId_.*?\n  \}\n",
            "",
            cpu,
            flags=re.MULTILINE | re.DOTALL,
        )
        temp = "when_LsuL1Plugin_l288" + ("_" + str(idx) if idx else "")
        cpu = re.sub(rf"^  (?:val )?(?:{temp}|{prefix}_(?:hits|lock)) .*\n", "", cpu, flags=re.MULTILINE)
    return cpu


def bind_sources(cpu):
    for lane in range(2):
        for layer, stage in (("early", 0), ("late", 2)):
            name = f"{layer}{lane}"
            src = f"execute_ctrl{stage}_down_"
            dest = f"execute_ctrl{stage + 1}_down_"
            path = f"{name}_SrcPlugin_"
            suffix = f"_lane{lane}"
            start = cpu.index("  _zz_" + src + path + "SRC1" + suffix + " := 0.")
            end = cpu.index("\n", cpu.index("  " + dest + path + "LESS" + suffix + " := mux", start))
            module = "StoreSources" if "31, 25)" in cpu[start:end] else "Sources"
            rows = [f"  val {name}_src = Module({module})", f"  val {name}_math = Module(AddSub)"]
            for inst in ("src", "math"):
                rows.extend([f"  {name}_{inst}.clk := clk", f"  {name}_{inst}.reset := reset"])
            for key, sig in (
                ("instruction", "Decode_UOP"),
                ("pc", "PC"),
                ("RS1", "integer_RS1"),
                ("RS2", "integer_RS2"),
            ):
                rows.append(f"  {name}_src.{key} := {src}{sig}{suffix}")
            for i in (1, 2):
                rows.extend(
                    [
                        f"  {name}_src.ctrl{i} := {src}{path}logic_SRC{i}_CTRL{suffix}",
                        f"  {src}{path}SRC{i}{suffix} := {name}_src.value{i}",
                        f"  {name}_math.SRC{i} := {dest}{path}SRC{i}{suffix}",
                    ]
                )
            for key in ("REVERT", "ZERO", "UNSIGNED"):
                rows.append(f"  {name}_math.{key} := {dest}SrcStageables_{key}{suffix}")
            rows.extend(
                [
                    f"  {dest}{path}ADD_SUB{suffix} := {name}_math.sum",
                    f"  {dest}{path}LESS{suffix} := {name}_math.less",
                ]
            )
            cpu = cpu[:start] + "\n".join(rows) + cpu[end:]
            cpu = re.sub(
                rf"^  (?:val )?(?:_zz_{src}{path}SRC[12]{suffix}|{path}logic_addsub_combined_rs2Patched) .*\n",
                "",
                cpu,
                flags=re.MULTILINE,
            )
    return cpu
