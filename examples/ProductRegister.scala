import chisel3._
import chisel3.util.{Cat, FillInterleaved}

// One 32-bit scratch register at byte offset zero of a 4 KiB MMIO window.
// A zero mask reads the register. Writes use the low four bus byte lanes.
class ProductRegister(initial: Int) extends Module {
  require(initial > 0)
  val io = IO(new Bundle {
    val valid = Input(Bool())
    val address = Input(UInt(12.W))
    val wdata = Input(UInt(128.W))
    val wmask = Input(UInt(16.W))
    val rdata = Output(UInt(128.W))
    val error = Output(Bool())
  })

  val value = RegInit(initial.U(32.W))
  val legal = io.address(11, 2) === 0.U && !io.wmask(15, 4).orR
  val mask = FillInterleaved(8, io.wmask(3, 0))
  val write = mask.orR

  when (io.valid && legal && write) {
    value := (value & ~mask) | (io.wdata(31, 0) & mask)
  }
  io.rdata := Mux(io.valid && legal && !write, Cat(0.U(96.W), value), 0.U(128.W))
  io.error := io.valid && !legal
}
