// Standalone machine-mode CSR implementation for Sodor RV32I. This uses
// Sodor's CSRFile handshake. Direct mtvec only. Unknown CSRs read zero and
// ignore writes. No CSR-access traps, debug mode, PMP, virtualization or HPM.
// The decode and ungated_clock inputs retain upstream wiring. These cores
// use a single clock and their own instruction decode.
class CoreInterrupts(hasBeu: Boolean) extends Bundle {
  val msip = Bool()
  val mtip = Bool()
  val meip = Bool()
}

class SodorCSR extends Module {
  val io = IO(new Bundle {
    val rw = new Bundle {
      val addr = Input(UInt(12.W))
      val cmd = Input(UInt(3.W))
      val wdata = Input(UInt(32.W))
      val rdata = Output(UInt(32.W))
    }
    val decode = Vec(1, new Bundle {
      val inst = Input(UInt(32.W))
    })
    val hartid = Input(UInt(32.W))
    val interruptible = Input(Bool())
    val interrupts = Input(new CoreInterrupts(false))
    val pc = Input(UInt(32.W))
    val retire = Input(Bool())
    val exception = Input(Bool())
    val cause = Input(UInt(32.W))
    val tval = Input(UInt(32.W))
    val ungated_clock = Input(Clock())
    val evec = Output(UInt(32.W))
    val interrupt = Output(Bool())
    val interrupt_cause = Output(UInt(32.W))
    val eret = Output(Bool())
  })

  val mcycle = RegInit(0.U(64.W))
  val minstret = RegInit(0.U(64.W))
  val mtvec = RegInit(0.U(32.W))
  val mscratch = RegInit(0.U(32.W))
  val mepc = RegInit(0.U(32.W))
  val mcause = RegInit(0.U(32.W))
  val mtval = RegInit(0.U(32.W))
  val mie = RegInit(0.U(32.W))
  val global = RegInit(false.B)
  val previous = RegInit(false.B)
  val mstatus = 0x1800.U(32.W) | (global << 3) | (previous << 7)
  val mip = (io.interrupts.meip << 11) | (io.interrupts.mtip << 7) | (io.interrupts.msip << 3)
  val pending = mip & mie
  io.interrupt := io.interruptible && global && pending.orR
  val irq = Mux(pending(11), 11.U(4.W), Mux(pending(3), 3.U(4.W), 7.U(4.W)))
  io.interrupt_cause := 0x80000000.U(32.W) | irq

  val addr = io.rw.addr
  io.rw.rdata := MuxCase(0.U(32.W), Seq(
    (addr === 0x300.U) -> mstatus,
    (addr === 0x301.U) -> 0x40000100.U(32.W),
    (addr === 0x304.U) -> mie,
    (addr === 0x305.U) -> mtvec,
    (addr === 0x340.U) -> mscratch,
    (addr === 0x341.U) -> mepc,
    (addr === 0x342.U) -> mcause,
    (addr === 0x343.U) -> mtval,
    (addr === 0x344.U) -> mip,
    (addr === 0xf14.U) -> io.hartid,
    (addr === 0xb00.U || addr === 0xc00.U) -> mcycle(31,0),
    (addr === 0xb80.U || addr === 0xc80.U) -> mcycle(63,32),
    (addr === 0xb02.U || addr === 0xc02.U) -> minstret(31,0),
    (addr === 0xb82.U || addr === 0xc82.U) -> minstret(63,32)
  ))
  val cmd = io.rw.cmd
  val next = Mux(cmd === CSR.S, io.rw.rdata | io.rw.wdata,
                 Mux(cmd === CSR.C, io.rw.rdata & ~io.rw.wdata, io.rw.wdata))
  val system = cmd === CSR.I
  val mret = system && addr === 0x302.U
  val breakpoint = system && addr === 1.U
  val trap = io.exception || io.interrupt || (system && !mret)
  io.eret := system
  io.evec := Mux(mret && !trap, mepc, mtvec)

  mcycle := mcycle + 1.U
  when (io.retire && !trap) {
    minstret := minstret + 1.U
  }
  when (trap) {
    mepc := io.pc & 0xfffffffc.U
    mcause := Mux(io.exception || io.interrupt, io.cause, Mux(breakpoint, 3.U, Mux(addr === 0.U, 11.U, 2.U)))
    mtval := Mux(io.exception, io.tval, Mux(breakpoint && !io.interrupt, io.pc, 0.U))
    previous := global
    global := false.B
  } .elsewhen (mret) {
    global := previous
    previous := true.B
  } .elsewhen (cmd === CSR.W || cmd === CSR.S || cmd === CSR.C) {
    when (addr === 0x300.U) {
      global := next(3)
      previous := next(7)
    }
    when (addr === 0x304.U) { mie := next & 0x888.U }
    when (addr === 0x305.U) { mtvec := next & 0xfffffffc.U }
    when (addr === 0x340.U) { mscratch := next }
    when (addr === 0x341.U) { mepc := next & 0xfffffffc.U }
    when (addr === 0x342.U) { mcause := next }
    when (addr === 0x343.U) { mtval := next }
    when (addr === 0xb00.U) { mcycle := Cat(mcycle(63,32), next) }
    when (addr === 0xb80.U) { mcycle := Cat(next, mcycle(31,0)) }
    when (addr === 0xb02.U) { minstret := Cat(minstret(63,32), next) }
    when (addr === 0xb82.U) { minstret := Cat(next, minstret(31,0)) }
  }
}
