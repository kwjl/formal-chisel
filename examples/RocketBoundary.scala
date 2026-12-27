package cold.example

import freechips.rocketchip.rocket.WithNBigCores
import chisel3._
import freechips.rocketchip.diplomacy.{AddressSet, RegionType, TransferSizes}
import freechips.rocketchip.interrupts.{IntSinkNode, IntSinkPortSimple, IntSourceNode, IntSourcePortSimple}
import freechips.rocketchip.resources.BindingScope
import freechips.rocketchip.subsystem._
import freechips.rocketchip.tile.{MaxHartIdBits, PriorityMuxHartIdFromSeq}
import freechips.rocketchip.tilelink.{TLManagerNode, TLSlaveParameters, TLSlavePortParameters}
import org.chipsalliance.cde.config.{Config, Parameters}
import org.chipsalliance.diplomacy.bundlebridge.BundleBridgeSource
import org.chipsalliance.diplomacy.lazymodule.{LazyModule, LazyModuleImp}

// Supply the peer parameters that Diplomacy needs to construct the public
// RocketTile interface. The boundary describes one representative tile.
final class Boundary(implicit p: Parameters) extends LazyModule with BindingScope {
  val tiles = p(TilesLocated(InSubsystem)).collect { case b: RocketTileAttachParams => b }
  require(tiles.size == 64 && tiles.map(_.tileParams.tileId) == (0 until 64))
  val first = tiles.head
  val tile = LazyModule(first.tileParams.instantiate(
    first.crossingParams, PriorityMuxHartIdFromSeq(Seq(first.tileParams))))

  val block = TransferSizes(64, 64)
  val transfers = TransferSizes(1, 64)
  val memory = TLSlaveParameters.v1(
    address = Seq(AddressSet(0x80000000L, 0x7fffffffL)),
    regionType = RegionType.TRACKED,
    executable = true,
    supportsAcquireT = block, supportsAcquireB = block,
    supportsGet = transfers, supportsPutFull = transfers, supportsPutPartial = transfers)
  val ioTransfers = TransferSizes(1, 4096)
  val uncached = TLSlaveParameters.v1(
    address = Seq(AddressSet(0, 0x7fffffffL)),
    regionType = RegionType.UNCACHED,
    executable = true,
    supportsGet = ioTransfers, supportsPutFull = ioTransfers, supportsPutPartial = ioTransfers,
    fifoId = Some(0))
  val manager = TLManagerNode(Seq(TLSlavePortParameters.v1(
    Seq(memory, uncached), beatBytes = 16, endSinkId = 16, minLatency = 1)))
  val boundary = tile { tile.makeMasterBoundaryBuffers(first.crossingParams.crossingType) }
  manager := boundary :=* tile.masterNode

  val hartId = BundleBridgeSource(() => UInt(p(MaxHartIdBits).W))
  val resetVector = BundleBridgeSource(() => UInt(32.W))
  tile.hartIdNode := hartId
  tile.resetVectorNode := resetVector

  val debug = IntSourceNode(IntSourcePortSimple())
  val local = IntSourceNode(IntSourcePortSimple(num = 2))
  val machine = IntSourceNode(IntSourcePortSimple())
  val supervisor = IntSourceNode(IntSourcePortSimple())
  tile.intInwardNode := debug
  tile.intInwardNode := local
  tile.intInwardNode := machine
  tile.intInwardNode := supervisor
  val halt = IntSinkNode(IntSinkPortSimple())
  val cease = IntSinkNode(IntSinkPortSimple())
  val wfi = IntSinkNode(IntSinkPortSimple())
  halt := tile.haltNode
  cease := tile.ceaseNode
  wfi := tile.wfiNode
  val trace = tile.traceSourceNode.makeSink()
  val traceCore = tile.traceCoreSourceNode.makeSink()
  override lazy val module = new LazyModuleImp(this)
}

object RocketBoundary {
  def design(): RawModule = {
    implicit val p: Parameters = new Config((site, here, up) => {
      case MaxHartIdBits => 10
      case SystemBusKey => up(SystemBusKey, site).copy(beatBytes = 16)
    }) ++ new WithNBigCores(64) ++ new WithoutTLMonitors ++ new BaseSubsystemConfig
    val boundary = LazyModule(new Boundary)
    boundary.tile.module
  }
}
