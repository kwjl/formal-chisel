// Only the differential test compiles this with the pinned Scala reference.
package cold

import boom.v4.common._
import chisel3.DirectEvents
import chisel3.stage.{ChiselCircuitAnnotation, ChiselGeneratorAnnotation}
import freechips.rocketchip.tilelink.TLEdgeParameters
import freechips.rocketchip.interrupts.IntSourceNode
import org.chipsalliance.diplomacy.lazymodule.LazyModule
import freechips.rocketchip.rocket._
import freechips.rocketchip.subsystem._
import freechips.rocketchip.tile.{MaxHartIdBits, RocketTileParams, TileKey}
import org.chipsalliance.cde.config.{Config, Parameters}

object ConfigOracle {
  // Compare scalar constructor arguments, including defaults, without
  // evaluating any hardware-producing closures or derived Chisel fields.
  private def fields(p: Product): ujson.Obj = {
    val obj = ujson.Obj("type" -> p.productPrefix)
    p.productElementNames.zip(p.productIterator).foreach {
      case (k, v: Int) => obj(k) = v
      case (k, v: Boolean) => obj(k) = v
      case _ =>
    }
    obj
  }

  private def option(p: Option[Product]): ujson.Obj =
    p.map(fields).getOrElse(ujson.Obj("type" -> "None"))

  private def config(mixins: Parameters): Parameters =
    new Config((site, here, up) => {
      case MaxHartIdBits => 10
      case SystemBusKey => up(SystemBusKey, site).copy(beatBytes = 16)
    }) ++ mixins ++ new WithoutTLMonitors ++ new BaseSubsystemConfig

  private def boundary(name: String, e: TLEdgeParameters, sources: Seq[IntSourceNode]): Unit = {
    val b = e.bundle
    val interrupts = sources.map(_.edges.out.head.source.num)
    val ids = e.master.clients.flatMap(c => c.sourceId.start until c.sourceId.end).sorted
    println(ujson.write(ujson.Obj("design" -> name, "boundary" -> ujson.Obj(
      "shortName" -> b.shortName, "beatBytes" -> e.slave.beatBytes,
      "addressBits" -> b.addressBits, "dataBits" -> b.dataBits, "hasBCE" -> b.hasBCE,
      "sourceBits" -> b.sourceBits, "sinkBits" -> b.sinkBits, "sizeBits" -> b.sizeBits,
      "endSourceId" -> e.master.endSourceId, "endSinkId" -> e.slave.endSinkId,
      "minLatency" -> e.slave.minLatency, "maxTransfer" -> e.maxTransfer,
      "interruptBits" -> interrupts.sum, "interrupts" -> ujson.Arr.from(interrupts),
      "ids" -> ujson.Arr.from(ids)))))
  }

  private def boomBoundary(): Unit = {
    implicit val p: Parameters = config(new WithNLargeBooms(64))
    val b = LazyModule(new Boundary)
    boundary("boom", b.manager.edges.in.head, Seq(b.debug, b.local, b.machine, b.supervisor))
  }

  private def rocketBoundary(): Unit = {
    implicit val p: Parameters = config(new WithNBigCores(64))
    val b = LazyModule(new example.Boundary)
    boundary("rocket", b.manager.edges.in.head, Seq(b.debug, b.local, b.machine, b.supervisor))
  }

  // Standalone AMOALU keeps both outputs, including out_unmasked which is
  // optimized away in the linked BOOM design. Use the original Chisel class.
  private def amos(dir: java.nio.file.Path): Unit = {
    implicit val p: Parameters = Parameters.empty
    Seq(32, 64, 128).foreach { bits =>
      val phase = new chisel3.stage.phases.Elaborate
      val result = phase.transform(Seq(ChiselGeneratorAnnotation(() => new AMOALU(bits))))
      val circuit = result.collectFirst { case c: ChiselCircuitAnnotation => c.elaboratedCircuit }.get
      DirectEvents.write(circuit, "[]", dir.resolve(s"scala-$bits.fcb"))
    }
  }

  private def alus(dir: java.nio.file.Path): Unit = {
    for {
      bits <- Seq(32, 64)
      zbb <- Seq(false, true)
      zbs <- Seq(false, true)
      cz <- Seq(false, true)
    } {
      val parameters = RocketTileParams(core = RocketCoreParams(
        xLen = bits,
        pgLevels = if (bits == 32) 2 else 3,
        useZbb = zbb,
        useZbs = zbs,
        useConditionalZero = cz
      ))
      implicit val p: Parameters = new Config((_, _, _) => {
        case TileKey => parameters
      }) ++ new BaseSubsystemConfig
      val phase = new chisel3.stage.phases.Elaborate
      val result = phase.transform(Seq(ChiselGeneratorAnnotation(() => new ALU())))
      val circuit = result.collectFirst { case c: ChiselCircuitAnnotation => c.elaboratedCircuit }.get
      DirectEvents.write(circuit, "[]", dir.resolve(s"alu-$bits-$zbb-$zbs-$cz.fcb"))
    }
  }

  def main(args: Array[String]): Unit = {
    val cases = Seq[(String, Parameters)](
      "new WithNLargeBooms(64)" -> new WithNLargeBooms(64),
      "new WithNSmallBooms()" -> new WithNSmallBooms(),
      "new WithNMediumBooms()" -> new WithNMediumBooms(),
      "new WithNMegaBooms()" -> new WithNMegaBooms(),
      "new WithNMegaTapeoutBooms()" -> new WithNMegaTapeoutBooms(),
      "new WithNGigaBooms()" -> new WithNGigaBooms(),
      "new WithNCS152BaselineBooms()" -> new WithNCS152BaselineBooms(),
      "new WithNCS152DefaultBooms()" -> new WithNCS152DefaultBooms(),
      "new WithNSmallCores(2)" -> new WithNSmallCores(2),
      "new WithNMedCores(2)" -> new WithNMedCores(2),
      "new WithNBigCores(2)" -> new WithNBigCores(2),
      "new WithNHugeCores(2)" -> new WithNHugeCores(2),
      "new WithRV32 ++ new WithNBigCores(2)" -> (new WithRV32 ++ new WithNBigCores(2)),
      "new WithL1ICacheSets(256) ++ new WithoutFPU ++ new WithNBoomPerfCounters(11) ++ new WithNLargeBooms(2) ++ new WithNBigCores(3)" ->
        (new WithL1ICacheSets(256) ++ new WithoutFPU ++ new WithNBoomPerfCounters(11) ++ new WithNLargeBooms(2) ++ new WithNBigCores(3))
    )
    cases.foreach { case (expr, mixins) =>
      val p = config(mixins)

      val tiles = p(TilesLocated(InSubsystem)).map {
        case b: BoomTileAttachParams =>
          val t = b.tileParams
          val c = fields(t.core)
          c("issueParams") = ujson.Arr.from(t.core.issueParams.map(fields))
          c("fpu") = option(t.core.fpu)
          ujson.Obj("tileParams" -> ujson.Obj("tileId" -> t.tileId, "core" -> c,
            "dcache" -> option(t.dcache), "icache" -> option(t.icache)))
        case r: RocketTileAttachParams =>
          val t = r.tileParams
          val c = fields(t.core)
          c("fpu") = option(t.core.fpu)
          c("mulDiv") = option(t.core.mulDiv)
          ujson.Obj("tileParams" -> ujson.Obj("tileId" -> t.tileId, "core" -> c,
            "dcache" -> option(t.dcache), "icache" -> option(t.icache)))
      }
      println(ujson.write(ujson.Obj("expression" -> expr, "config" -> ujson.Obj(
        "numTiles" -> p(NumTiles), "beatBytes" -> p(SystemBusKey).beatBytes,
        "cacheBlockBytes" -> p(CacheBlockBytes), "hartBits" -> p(MaxHartIdBits),
        "tiles" -> ujson.Arr.from(tiles)))))
    }
    boomBoundary()
    rocketBoundary()
    amos(java.nio.file.Paths.get(args.head))
    alus(java.nio.file.Paths.get(args.head))

    val phase = new chisel3.stage.phases.Elaborate
    val result = phase.transform(Seq(ChiselGeneratorAnnotation(() =>
      new example.RotatingXor(n = 3, width = 4))))
    val circuit = result.collectFirst { case c: ChiselCircuitAnnotation => c.elaboratedCircuit }.get
    DirectEvents.write(circuit, "[]", java.nio.file.Paths.get(args.head, "lanes.fcb"))
    val queues = phase.transform(Seq(ChiselGeneratorAnnotation(() =>
      new example.BufferedFanIn(n = 3, width = 17, depth = 3))))
    val fanIn = queues.collectFirst { case c: ChiselCircuitAnnotation => c.elaboratedCircuit }.get
    DirectEvents.write(fanIn, "[]", java.nio.file.Paths.get(args.head, "fanInOracle.fcb"))
  }
}
