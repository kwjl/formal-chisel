// Convert a blocking, lane-aligned request into a two-beat AXI4 burst.
// Address and write channels can stall independently, including W before AW.
class NativeAXI extends Module {
  val io = IO(new Bundle {
    val valid = Input(Bool())
    val ready = Output(Bool())
    val address = Input(UInt(32.W))
    val wdata = Input(UInt(128.W))
    val wmask = Input(UInt(16.W))
    val rdata = Output(UInt(128.W))
    val error = Output(Bool())
    val aw_ready = Input(Bool())
    val aw_valid = Output(Bool())
    val aw_bits_addr = Output(UInt(32.W))
    val w_ready = Input(Bool())
    val w_valid = Output(Bool())
    val w_bits_data = Output(UInt(64.W))
    val w_bits_strb = Output(UInt(8.W))
    val w_bits_last = Output(Bool())
    val b_ready = Output(Bool())
    val b_valid = Input(Bool())
    val b_bits_id = Input(UInt(4.W))
    val b_bits_resp = Input(UInt(2.W))
    val ar_ready = Input(Bool())
    val ar_valid = Output(Bool())
    val ar_bits_addr = Output(UInt(32.W))
    val r_ready = Output(Bool())
    val r_valid = Input(Bool())
    val r_bits_id = Input(UInt(4.W))
    val r_bits_data = Input(UInt(64.W))
    val r_bits_resp = Input(UInt(2.W))
    val r_bits_last = Input(Bool())
  })

  val addressSent = RegInit(false.B)
  val dataSent = RegInit(false.B)
  val second = RegInit(false.B)
  val failed = RegInit(false.B)
  val first = Reg(UInt(64.W))
  val writing = io.wmask.orR
  val active = io.valid && !reset.asBool
  val base = Cat(io.address(31,4), 0.U(4.W))
  io.ar_bits_addr := base
  io.aw_bits_addr := base
  io.ar_valid := active && !writing && !addressSent
  io.aw_valid := active && writing && !addressSent
  io.w_valid := active && writing && !dataSent
  io.w_bits_data := Mux(second, io.wdata(127,64), io.wdata(63,0))
  io.w_bits_strb := Mux(second, io.wmask(15,8), io.wmask(7,0))
  io.w_bits_last := second
  io.b_ready := addressSent && dataSent
  io.r_ready := addressSent && !writing
  val rFire = io.r_ready && io.r_valid
  val bFire = io.b_ready && io.b_valid
  val badRead = io.r_bits_resp(1) || io.r_bits_id.orR || io.r_bits_last =/= second
  val done = bFire || (rFire && io.r_bits_last)
  io.ready := done
  io.error := done && Mux(writing, io.b_bits_resp(1) || io.b_bits_id.orR, badRead || failed)
  io.rdata := Cat(io.r_bits_data, first)

  when ((io.ar_valid && io.ar_ready) || (io.aw_valid && io.aw_ready)) {
    addressSent := true.B
  }
  when (io.w_valid && io.w_ready) {
    dataSent := second
    second := true.B
  }
  when (rFire) {
    first := io.r_bits_data
    failed := failed || badRead
    second := true.B
  }
  when (done) {
    addressSent := false.B
    second := false.B
    dataSent := false.B
    failed := false.B
  }
}
