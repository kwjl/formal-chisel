package cold

import java.nio.file.{Files, Paths}

import boom.v4.common.{BoomTileAttachParams, WithNLargeBooms}
import chisel3._
import chisel3.stage.{ChiselCircuitAnnotation, ChiselGeneratorAnnotation}
import firrtl.passes.InlineAnnotation
import firrtl.transforms.{BlackBoxInlineAnno, DontTouchAnnotation}
import freechips.rocketchip.diplomacy.{AddressSet, RegionType, TransferSizes}
import freechips.rocketchip.interrupts.{IntSinkNode, IntSinkPortSimple, IntSourceNode, IntSourcePortSimple}
import freechips.rocketchip.resources.BindingScope
import freechips.rocketchip.subsystem._
import freechips.rocketchip.tile.MaxHartIdBits
import freechips.rocketchip.tilelink.{TLManagerNode, TLSlaveParameters, TLSlavePortParameters}
import org.chipsalliance.cde.config.{Config, Parameters}
import org.chipsalliance.diplomacy.bundlebridge.BundleBridgeSource
import org.chipsalliance.diplomacy.lazymodule.{LazyModule, LazyModuleImp}

// Supply the peer parameters that Diplomacy needs to construct the public
// BoomTile interface. Only the tile itself will be elaborated into hardware.
private final class Boundary(implicit p: Parameters) extends LazyModule with BindingScope {
  val tiles = p(TilesLocated(InSubsystem)).collect { case b: BoomTileAttachParams => b }
  require(tiles.size == 64 && tiles.map(_.tileParams.tileId) == (0 until 64))
  val first = tiles.head
  val tile = LazyModule(first.tileParams.instantiate(first.crossingParams, first.lookup))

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

object Elaborate {
  private def design(): RawModule = {
    implicit val p: Parameters = new Config((site, here, up) => {
      case MaxHartIdBits => 10
      case SystemBusKey => up(SystemBusKey, site).copy(beatBytes = 16)
    }) ++ new WithNLargeBooms(64) ++ new WithoutTLMonitors ++ new BaseSubsystemConfig
    val boundary = LazyModule(new Boundary)
    boundary.tile.module
  }

  def main(args: Array[String]): Unit = {
    require(args.length == 1 || (args.length == 2 && args(1) == "--direct"),
      "usage: cold.Elaborate output [--direct]")
    val phase = new chisel3.stage.phases.Elaborate
    val result = phase.transform(Seq(ChiselGeneratorAnnotation(() => design())))
    val circuit = result.collectFirst { case c: ChiselCircuitAnnotation => c.elaboratedCircuit }.get
    require(circuit.name == "BoomTile", circuit.name)

    // Retain the RTL annotations used by this fixed design. Avoid reflective
    // JSON serialization of Chisel enum and decode-table metadata.
    val annos = circuit.annotations.collect {
      case a: BlackBoxInlineAnno => ujson.Obj(
        "class" -> "firrtl.transforms.BlackBoxInlineAnno", "target" -> a.target.serialize,
        "name" -> a.name, "text" -> a.text)
      case a: InlineAnnotation => ujson.Obj(
        "class" -> "firrtl.passes.InlineAnnotation", "target" -> a.target.serialize)
      case a: DontTouchAnnotation => ujson.Obj(
        "class" -> "firrtl.transforms.DontTouchAnnotation", "target" -> a.target.serialize)
    }
    if (args.length == 2) {
      DirectEvents.write(circuit, ujson.write(ujson.Arr.from(annos)), Paths.get(args(0)))
      return
    }
    val chunks = circuit.lazilySerialize(Nil).iterator
    val header = chunks.next()
    require(header.endsWith("circuit BoomTile :"), header)
    val writer = Files.newBufferedWriter(Paths.get(args(0)))
    try {
      writer.write(header)
      writer.write("%[")
      writer.write(ujson.write(ujson.Arr.from(annos)))
      writer.write("]")
      chunks.foreach(chunk => writer.write(chunk))
    } finally writer.close()
  }
}
