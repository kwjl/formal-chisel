package cold.example

import chisel3._

object LaneOps {
  def combine(xs: Seq[UInt])(f: (UInt, UInt) => UInt): UInt = xs.reduce(f)
}

class RotatingXor(n: Int = 4, width: Int = 8) extends Module {
  require(n > 0)
  val io = IO(new Bundle {
    val in = Input(Vec(n, UInt(width.W)))
    val out = Output(UInt(width.W))
  })
  val rotated = Seq.tabulate(n) { i =>
    val lane = Module(new Lane(width = width))
    lane.io.in := io.in(i)
    lane.io.out
  }
  io.out := LaneOps.combine(rotated)((a, b) => a ^ b)
}
