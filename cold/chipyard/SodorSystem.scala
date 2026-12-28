// The CPU class, latency and negotiated memory map are supplied by
// sodor_system.py before native elaboration. All bindings below are Chisel.
class SodorSystem extends Module {
  val io = IO(new Bundle {
    val hartid = Input(UInt(32.W))
    val interrupt = Input(new CoreInterrupts(false))
    val preload_address = Input(UInt(32.W))
    val preload_data = Input(UInt(32.W))
    val preload_mask = Input(UInt(4.W))
    val preload_rdata = Output(UInt(32.W))
    val device_valid = Output(Bool())
    val device_address = Output(UInt(32.W))
    val device_wdata = Output(UInt(128.W))
    val device_wmask = Output(UInt(16.W))
    val device_rdata = Input(UInt(128.W))
    val device_error = Input(Bool())
  })
  val cpu = Module(new SodorCoreType())
  cpu.io.ddpath.addr := 0.U
  cpu.io.ddpath.wdata := 0.U
  cpu.io.ddpath.validreq := false.B
  cpu.io.ddpath.resetpc := false.B
  cpu.io.dcpath.halt := false.B
  cpu.io.interrupt := io.interrupt
  cpu.io.hartid := io.hartid
  cpu.io.reset_vector := SodorResetVector.U

  val ports = SodorPortCount
  val sync = SodorSynchronous
  val paused = reset.asBool
  val data = if (ports == 1) cpu.io.mem else cpu.io.dmem
  val req = data.req.bits
  val addr = req.addr
  val valid = !paused && data.req.valid
  val store = valid && req.fcn === 1.U
  val offset = Cat(addr(1, 0), 0.U(3.W))
  val size = req.typ(1, 0)
  val mask = Mux(size === 1.U, 1.U, Mux(size === 2.U, 3.U, 15.U))
  val storeMask = (mask << addr(1, 0))(3, 0)
  val storeData = (req.data << offset)(31, 0)

  // The DTIM range exposed by SodorTile is 256 KiB. A debug host can
  // preload masked words under reset and observe the running system.
  val scratch = Mem(SodorScratchWords, Vec(4, UInt(8.W)))
  def inScratch(a: UInt) = SodorScratchSelect
  def scratchIndex(a: UInt) = a(SodorScratchMSB, 2)
  val writeAddress = Mux(paused, io.preload_address, addr)
  val writeMask = Mux(paused, io.preload_mask, Mux(store, storeMask, 0.U))
  val writeData = Mux(paused, io.preload_data, storeData)
  val lanes = VecInit((0 until 4).map(i => writeData(8*i+7, 8*i)))
  when (inScratch(writeAddress) && writeMask.orR) {
    scratch.write(scratchIndex(writeAddress), lanes, writeMask.asBools)
  }
  io.preload_rdata := Mux(inScratch(io.preload_address),
    scratch.read(scratchIndex(io.preload_address)).asUInt, 0.U)

  // ROM is little endian, zero-padded outside the assembled image.
  val rom = VecInit(Seq(SodorBootWords))
  def readMemory(a: UInt, other: UInt) = {
    val offset = a(SodorRomMSB, 2)
    val inRom = SodorRomSelect && offset < rom.length.U
    Mux(inScratch(a), scratch.read(scratchIndex(a)).asUInt,
      Mux(inRom, rom(offset), other))
  }
  def respond(port: MemPortIo, result: UInt) = {
    val fire = !paused && port.req.valid
    port.req.ready := true.B
    port.resp.valid := (if (sync) RegNext(fire, false.B) else fire)
    port.resp.bits.data := (if (sync) RegNext(result) else result)
  }
  if (ports == 2) {
    respond(cpu.io.imem, readMemory(cpu.io.imem.req.bits.addr, 0.U))
  }

  // CLINT and PLIC occupy 32-bit lanes of the common 128-bit MMIO port.
  val device = SodorDeviceSelect
  io.device_valid := valid && device
  io.device_address := addr
  io.device_wdata := Fill(4, storeData)
  io.device_wmask := Mux(store && device, storeMask << Cat(addr(3, 2), 0.U(2.W)), 0.U)
  val response = (io.device_rdata >> Cat(addr(3, 2), 0.U(5.W)))(31, 0)
  val word = readMemory(addr, Mux(device && !io.device_error, response, 0.U))
  val shifted = word >> offset
  val signed = !req.typ(2)
  val byteData = Cat(Fill(24, signed && shifted(7)), shifted(7, 0))
  val halfData = Cat(Fill(16, signed && shifted(15)), shifted(15, 0))
  respond(data, Mux(size === 1.U, byteData, Mux(size === 2.U, halfData, word)))
}
