// Explicit Scala reference. This elaborates Chipyard's system boundary,
// including the actual per-tile clock and reset groups and memory fabric.
package cold.chipyard

import java.nio.{ByteBuffer, ByteOrder}
import java.nio.file.{Files, Paths}
import org.chipsalliance.cde.config.{Config, Parameters}
import org.chipsalliance.diplomacy.lazymodule.LazyModule
import freechips.rocketchip.devices.debug.DebugModuleKey
import freechips.rocketchip.devices.tilelink.BootROMLocated
import freechips.rocketchip.subsystem._
import freechips.rocketchip.tile.MaxHartIdBits
import freechips.rocketchip.system.BaseConfig
import freechips.rocketchip.rocket.WithNBigCores
import freechips.rocketchip.util.SystemFileName
import sodor.common._

// The Rocket image writes custom CSR 0x7c1 and uses RV64 instructions.
// These tiles boot a preloaded payload directly, on every hart.
private object Boot {
  private val image = "portable-bootrom.img"
  private def targets(name: String) =
    name.startsWith("sodor") || Set("ibex", "cva6", "vexii", "shuttle", "shuttle3")(name)

  def config(name: String): Config = new Config((site, here, up) => {
    case BootROMLocated(InSubsystem) if targets(name) =>
      up(BootROMLocated(InSubsystem), site).map { rom =>
        rom.copy(hang = rom.address, contentFileName = SystemFileName(image))
      }
    case TilesLocated(InSubsystem) if name == "ibex" =>
      val dm = site(DebugModuleKey).get
      up(TilesLocated(InSubsystem), site).map {
        case tile: ibex.IbexTileAttachParams =>
          val params = tile.tileParams
          val core = params.core.copy(dmHaltAddr = dm.debugEntry.toInt, dmExceptionAddr = dm.debugException.toInt)
          tile.copy(tileParams = params.copy(core = core))
        case tile => tile
      }
  })

  def emit(name: String)(implicit p: Parameters): Unit = if (targets(name)) {
    val roms = p(BootROMLocated(InSubsystem))
    require(roms.size == 1 && roms.head.appendDTB && roms.head.driveResetVector)
    require(roms.head.address == 0x10000 && roms.head.hang == roms.head.address)
    if (name.startsWith("sodor")) {
      val dtim = p(TilesLocated(InSubsystem)).collect {
        case tile: SodorTileAttachParams => tile.tileParams.scratchpad.scratch
      }
      require(dtim == Seq(Some(BigInt(0x80000000L))))
    } else require(p(ExtMem).exists(_.master.base == 0x80000000L))
    // Ibex takes mtvec from boot_addr_i[31:8] and starts at that base + 0x80.
    // Reserve trap slots (including CVA6's +0x40) with a self-loop.
    val entry = if (name == "ibex") 0x80 else 0
    val dtb = entry + 0x80 // BootROM.attach appends the negotiated DTB here.
    val rom = ByteBuffer.allocate(dtb).order(ByteOrder.LITTLE_ENDIAN)
    while (rom.hasRemaining) rom.putInt(0x0000006f) // j .
    rom.position(entry)
    rom.putInt(0xf1402573) // csrr a0,mhartid
    rom.putInt(0x00000597) // auipc a1,0
    rom.putInt(0x07c58593) // addi a1,a1,0x7c (DTB relative to AUIPC)
    rom.putInt(0x00100293) // li t0,1
    rom.putInt(0x01f29293) // slli t0,t0,31 (zero-extended on RV64)
    rom.putInt(0x00028067) // jr t0
    Files.write(Paths.get(image), rom.array())
  }
}

object SystemBuild {
  def main(args: Array[String]): Unit = {
    require(args.length == 3, "expected core name, hart count and firtool path")
    val name = args(0)
    val n = args(1).toInt
    require(n >= 1 && n <= 64)
    val scratch = name.startsWith("sodor")
    val tiles: Parameters = name match {
      case "rocket" => new freechips.rocketchip.rocket.WithCloneRocketTiles(n - 1) ++ new WithNBigCores(1)
      case "boom" => new boom.v4.common.WithCloneBoomTiles(n - 1) ++ new boom.v4.common.WithNLargeBooms(1)
      case "boom3" => new boom.v3.common.WithNLargeBooms(n)
      case "mixed" =>
        require(n >= 2)
        val rockets = n - n / 2
        new boom.v4.common.WithCloneBoomTiles(n / 2 - 1, rockets) ++
          new boom.v4.common.WithNLargeBooms(1) ++
          new freechips.rocketchip.rocket.WithCloneRocketTiles(rockets - 1) ++
          new WithNBigCores(1)
      case "shuttle" => new shuttle.common.WithNShuttleCores(n)
      case "shuttle3" => new shuttle.common.WithNShuttleCores(n, 3)
      case "ibex" => new ibex.WithNIbexCores(n)
      case "cva6" => new cva6.WithNCVA6Cores(n)
      case "vexii" => new vexiiriscv.WithNVexiiRiscvCores(n)
      case "sodor1" => new WithNSodorCores(n, Stage1Factory)
      case "sodor2" => new WithNSodorCores(n, Stage2Factory)
      case "sodor3" => new WithNSodorCores(n, Stage3Factory(ports = 2))
      case "sodor3-single" => new WithNSodorCores(n, Stage3Factory(ports = 1))
      case "sodor5" => new WithNSodorCores(n, Stage5Factory)
      case "sodor-ucode" => new WithNSodorCores(n, UCodeFactory)
      case _ => throw new IllegalArgumentException(name)
    }
    val mem = if (scratch) new WithNoMemPort ++ new WithNBanks(0)
              else new WithInclusiveCache(writeBytes = if (name == "ibex") 4 else 8)
    val bus = new Config((site, here, up) => {
      case SystemBusKey if name.startsWith("boom") || name == "mixed" =>
        up(SystemBusKey, site).copy(beatBytes = 16)
      case MaxHartIdBits => 10
    })
    implicit val p: Parameters = Boot.config(name) ++ bus ++ tiles ++ mem ++
      new WithNoSlavePort ++ new WithDontDriveBusClocksFromSBus ++
      new WithClockGateModel ++ new WithCoherentBusTopology ++
      new WithoutTLMonitors ++ new BaseConfig
    val ids = p(TilesLocated(InSubsystem)).map(_.tileParams.tileId)
    require(ids.sorted == (0 until n))
    Boot.emit(name)
    val chip = LazyModule(new _root_.chipyard.ChipyardSystem)
    circt.stage.ChiselStage.emitSystemVerilogFile(chip.module,
      Array("--target-dir", ".", "--firtool-binary-path", args(2)),
      Array("--disable-annotation-unknown", "--default-layer-specialization=disable",
        "-O=release", "--disable-all-randomization",
        "--lowering-options=disallowPortDeclSharing", "--strip-debug-info"))
    Files.writeString(Paths.get("harts.txt"), (p(MaxHartIdBits) +: ids).mkString(" ") + "\n")
    Files.writeString(Paths.get("system.dts"), chip.dts)
  }
}
