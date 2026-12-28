package cold.example

import chisel3._
import chisel3.util._

class BufferedFanIn(n: Int, width: Int, depth: Int) extends Module {
  require(n > 0 && width > 0 && depth > 0)
  val io = IO(new Bundle {
    val in = Flipped(Vec(n, Decoupled(UInt(width.W))))
    val out = Decoupled(UInt(width.W))
  })
  val arb = Module(new Arbiter(UInt(width.W), n))
  for (i <- 0 until n) {
    val q = Module(new Queue(UInt(width.W), depth, pipe = true))
    q.io.enq <> io.in(i)
    arb.io.in(i) <> q.io.deq
  }
  io.out <> arb.io.out
}
