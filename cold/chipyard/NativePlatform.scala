// The boot constants and address ranges come from the resolved system graph.
// A request commits on valid && ready. MMIO never allocates in the shared
// cache. RAM writes are write-through and invalidate matching read entries.
class NativePlatform extends Module {
  val io = IO(new Bundle {
    val valid = Input(Bool())
    val address = Input(UInt(32.W))
    val wmask = Input(UInt(16.W))
    val ready = Output(Bool())
    val rdata = Output(UInt(128.W))
    val error = Output(Bool())
    val mem_valid = Output(Bool())
    val mem_ready = Input(Bool())
    val mem_error = Input(Bool())
    val mem_rdata = Input(UInt(128.W))
    val device_valid = Output(Bool())
    val device_rdata = Input(UInt(128.W))
    val device_error = Input(Bool())
  })
  val a = io.address
  val ram = InMemory
  val device = InDevices
  val rom = InBootROM
  val write = io.wmask.orR
  val boot = VecInit(Seq(BootWords))
  val bootData = Mux(a(15, 4) < boot.length.U, boot(a(15, 4)), 0.U(128.W))

  // Direct-mapped cache of 1024 16-byte sectors. Clear only the valid bits
  // at reset. The tag and data arrays have one asynchronous read port.
  val lines = Mem(1024, UInt(146.W))
  val index = a(13, 4)
  val tag = a(31, 14)
  val line = lines.read(index)
  val present = RegInit(0.U(1024.W))
  val hit = present(index) && line(145, 128) === tag
  val select = (1.U(1024.W) << index)(1023, 0)
  val fill = !write && !hit
  io.mem_valid := io.valid && ram && (write || fill)
  when (io.mem_valid && io.mem_ready) {
    when (fill && !io.mem_error) {
      lines.write(index, Cat(tag, io.mem_rdata))
      present := present | select
    } .elsewhen (write && hit) {
      present := present & ~select
    }
  }
  io.device_valid := io.valid && device
  io.ready := !io.mem_valid || io.mem_ready
  io.rdata := Mux(ram, Mux(hit, line(127, 0), io.mem_rdata),
    Mux(rom, bootData, io.device_rdata))
  io.error := Mux(ram, io.mem_valid && io.mem_error,
    Mux(rom, write, !device || io.device_error))
}
