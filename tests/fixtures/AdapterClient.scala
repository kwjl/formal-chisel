import chisel3._
import chisel3.util.Cat

// Synthetic traffic source for the private CPU adapter ABI. This is a
// handshake test fixture, not a processor or a RISC-V implementation.
class AdapterClient(delay: Int, addressWidth: Int = 32) extends Module {
  require(delay > 0 && delay < 256)
  val io = IO(new Bundle {
    val hartid = Input(UInt(10.W))
    val reset_vector = Input(UInt(32.W))
    val msip = Input(Bool())
    val mtip = Input(Bool())
    val meip = Input(Bool())
    val seip = Input(Bool())
    val valid = Output(Bool())
    val address = Output(UInt(addressWidth.W))
    val wdata = Output(UInt(32.W))
    val wmask = Output(UInt(4.W))
    val ready = Input(Bool())
    val rdata = Input(UInt(32.W))
    val error = Input(Bool())
  })
  val countdown = RegInit(delay.U(8.W))
  when (countdown =/= 0.U) { countdown := countdown - 1.U }
  when (io.ready) { countdown := delay.U(8.W) }
  io.valid := countdown === 0.U
  io.address := io.reset_vector(addressWidth - 1, 0)
  io.wdata := Cat(0.U(22.W), io.hartid)
  io.wmask := 0.U
}
