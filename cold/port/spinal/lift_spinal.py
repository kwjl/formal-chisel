"""Reconstruct loops and replace the specialized Spinal PMA with native Chisel."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from loops import indent, loops
from remove_pipeline import (
    bind_decode,
    bind_integer,
    bind_lsu,
    bind_rvc,
    bind_sources,
    remove_pipeline,
    strip_stages,
)


def bind_predictor(cpu):
    """Replace the migrated GShare memory and control with the plugin instance."""

    def replace(first, following, replacement=""):
        nonlocal cpu
        start = cpu.index("  " + first)
        end = cpu.index("  " + following, start)
        cpu = cpu[:start] + replacement + cpu[end:]

    replace("val GSharePlugin_logic_mem_write_valid =", "val BtbPlugin_logic_ras_ptr_push =")
    replace("val _zz_GSharePlugin_logic_onLearn_hash =", "val BtbPlugin_logic_onLearn_hash =")
    replace("val GSharePlugin_logic_mem_counter =", "val BtbPlugin_logic_mem_lane0 =")
    replace("_zz_GSharePlugin_logic_onLearn_hash :=", "BtbPlugin_logic_onLearn_hash :=")
    replace(
        "when (GSharePlugin_logic_mem_write_valid)",
        "BtbPlugin_logic_ras_ptr_pushIt :=",
        """
  val gshare = Module(GSharePlugin)
  gshare.clk := clk
  gshare.reset := reset
  gshare.learn_valid := LearnPlugin_logic_learn_valid
  gshare.learn_taken := LearnPlugin_logic_learn_payload_taken
  gshare.learn_isBranch := LearnPlugin_logic_learn_payload_isBranch
  gshare.learn_pc := LearnPlugin_logic_learn_payload_pcOnLastSlice
  gshare.learn_history := LearnPlugin_logic_learn_payload_history
  gshare.ready := fetch_logic_ctrls_0_down_isReady
  gshare.fetch_pc := fetch_logic_ctrls_0_down_Fetch_WORD_PC
  gshare.fetch_history := fetch_logic_ctrls_0_down_Prediction_BRANCH_HISTORY
  gshare.prev_hash := fetch_logic_ctrls_1_down_GSharePlugin_logic_HASH
  gshare.bypass_valid := fetch_logic_ctrls_1_down_GSharePlugin_logic_BYPASS_valid
  gshare.bypass_address := fetch_logic_ctrls_1_down_GSharePlugin_logic_BYPASS_payload_address
  fetch_logic_ctrls_0_down_GSharePlugin_logic_HASH := gshare.hash
  fetch_logic_ctrls_0_down_GSharePlugin_logic_BYPASS_valid := gshare.write_valid
  fetch_logic_ctrls_0_down_GSharePlugin_logic_BYPASS_payload_address := gshare.write_address
  for i in 0 until 4 {
    gshare.learn_counter_${i} := LearnPlugin_logic_learn_payload_ctx_GSharePlugin_GSHARE_COUNTER_${i}
    gshare.bypass_data_${i} := fetch_logic_ctrls_1_down_GSharePlugin_logic_BYPASS_payload_data_${i}
    fetch_logic_ctrls_0_down_GSharePlugin_logic_BYPASS_payload_data_${i} := gshare.write_data_${i}
    fetch_logic_ctrls_1_down_GSharePlugin_GSHARE_COUNTER_${i} := gshare.response_${i}
  }
""".lstrip("\n"),
    )
    return "".join(
        line
        for line in cpu.splitlines(keepends=True)
        if not line.startswith(("  val _zz_30 =", "  _zz_30 :="))
    ).replace("GSharePlugin_logic_initializer_busy", "gshare.busy")


def lift(source, out):
    out.mkdir(exist_ok=True, parents=True)
    for path in source.glob("*.nch"):
        if path.stem not in ("Main", "VexiiRiscv"):
            continue
        if path.name == "Main.nch":
            manifest = (
                path.read_text()
                .replace(
                    "include VexiiRiscv\n",
                    "include VexiiRiscv\ninclude GSharePlugin\ninclude RvcDecompressor\ninclude IntegerLane\ninclude IntegerDecode\ninclude AtomicAlu\ninclude RefillArbiter\ninclude VictimArbiter\ninclude WriteArbiter\ninclude StoreSources\ninclude Sources\ninclude AddSub\n",
                )
                .replace("top VexiiRiscvTilelink", "top VexiiTile\ninclude VexiiTile\nscala VexiiPma()")
            )
            (out / path.name).write_text(
                manifest.replace("include RamAsyncMwMux\ninclude RamAsyncMwXor\n", "")
            )
            continue
        lines = path.read_text().splitlines()
        i = 2
        while lines[i].strip().startswith(("input ", "output ")):
            i += 1
        body = [line.strip() for line in lines[i:-1]]
        if path.name == "VexiiRiscv.nch":
            # The manager's ranges are known only when linking the tile.
            body.insert(0, "val pma = Module(VexiiPma)")
            body.extend(("pma.clock := clk", "pma.reset := reset"))
            for port, prefix, addr in (
                ("fetch", "FetchL1Plugin_logic_ctrl_pmaPort", "FetchL1Plugin_pmaBuilder"),
                ("cached", "LsuPlugin_logic_onPma_cached", "LsuPlugin_pmaBuilder_l1"),
                ("uncached", "LsuPlugin_logic_onPma_io", "LsuPlugin_pmaBuilder_io"),
            ):
                body.append(f"pma.io.{port} := {addr}_addressBits")
                for field in ["io", "fault"]:
                    dst = f"{prefix}_rsp_{field} := "
                    (j,) = [
                        k
                        for k, line in enumerate(body)
                        if line.startswith(dst) and not line.endswith("DontCare")
                    ]
                    body[j] = dst + f"pma.io.{port}_{field}"
        with (out / path.name).open("w") as f:
            f.write("\n".join(lines[:i]) + "\n")
            f.writelines(indent(loops([(None, line) for line in body])))
            f.write("}\n")
        if path.stem == "VexiiRiscv":
            cpu = out / path.name
            body = cpu.read_text()
            for step in (
                bind_predictor,
                remove_pipeline,
                bind_rvc,
                bind_integer,
                strip_stages,
                bind_decode,
                bind_lsu,
                bind_sources,
            ):
                body = step(body)
            cpu.write_text(body)


if __name__ == "__main__":
    lift(Path(sys.argv[1]), Path(sys.argv[2]))
