package cold.example

import chisel3._
import chisel3.util.Cat

trait RotateLane {
  def rotate(x: UInt, width: Int): UInt = Cat(x(width - 2, 0), x(width - 1))
}

class Lane(width: Int) extends Module with RotateLane {
  require(width > 1)
  val io = IO(new Bundle {
    val in = Input(UInt(width.W))
    val out = Output(UInt(width.W))
  })
  io.out := rotate(io.in, width)
}
