package cold

import java.nio.file.Paths

import chisel3.DirectEvents
import chisel3.stage.{ChiselCircuitAnnotation, ChiselGeneratorAnnotation}
import cold.example.RocketBoundary
import firrtl.passes.InlineAnnotation
import firrtl.transforms.{BlackBoxInlineAnno, DontTouchAnnotation}

// Independent reference for the complete tile, including the caches, core,
// debug and transport fabric. This is only run by the Scala differential test.
object RocketOracle {
  def main(args: Array[String]): Unit = {
    require(args.length == 1, "usage: cold.RocketOracle output.fcb")
    val result = new chisel3.stage.phases.Elaborate().transform(
      Seq(ChiselGeneratorAnnotation(() => RocketBoundary.design())))
    val circuit = result.collectFirst { case c: ChiselCircuitAnnotation => c.elaboratedCircuit }.get
    require(circuit.name == "RocketTile", circuit.name)
    val annos = circuit.annotations.collect {
      case a: BlackBoxInlineAnno => ujson.Obj(
        "class" -> "firrtl.transforms.BlackBoxInlineAnno", "target" -> a.target.serialize,
        "name" -> a.name, "text" -> a.text)
      case a: InlineAnnotation => ujson.Obj(
        "class" -> "firrtl.passes.InlineAnnotation", "target" -> a.target.serialize)
      case a: DontTouchAnnotation => ujson.Obj(
        "class" -> "firrtl.transforms.DontTouchAnnotation", "target" -> a.target.serialize)
    }
    DirectEvents.write(circuit, ujson.write(ujson.Arr.from(annos)), Paths.get(args(0)))
  }
}
