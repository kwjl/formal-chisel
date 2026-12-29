// The boot constants and address ranges come from the resolved system graph.
// A request commits on valid && ready. MMIO never allocates in the shared
// cache. RAM writes are write-through and invalidate matching read entries.
import chisel3._
import chisel3.util._

class NativePlatform(
    bootWords: Seq[Long], cacheLines: Int,
    ramLo: Int, ramPrefix: Int, romLo: Int, romPrefix: Int,
    clintLo: Int, clintPrefix: Int, plicLo: Int, plicPrefix: Int,
    peripheralPage: Int = 0) extends Module {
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
    val refill_valid = Input(Bool())
    val refill_address = Input(UInt(32.W))
    val device_valid = Output(Bool())
    val device_rdata = Input(UInt(128.W))
    val device_error = Input(Bool())
  })
  val a = io.address
  val ram = a(31, ramLo) === ramPrefix.U
  val onboard = (a(31, clintLo) === clintPrefix.U) || (a(31, plicLo) === plicPrefix.U)
  val device = if (peripheralPage == 0) onboard else onboard || (a(31, 12) === peripheralPage.U)
  val rom = a(31, romLo) === romPrefix.U
  val write = io.wmask.orR
  val boot = VecInit(Seq.tabulate(bootWords.size / 4) { i =>
    Cat(bootWords(i * 4 + 3).U(32.W), bootWords(i * 4 + 2).U(32.W),
        bootWords(i * 4 + 1).U(32.W), bootWords(i * 4).U(32.W))
  })
  val bootData = Mux(a(15, 4) < boot.length.U, boot(a(15, 4)), 0.U(128.W))

  // Direct-mapped cache of 16-byte sectors. Clear only the valid bits
  // at reset. The tag and data arrays have one asynchronous read port.
  val tagLo = log2Ceil(cacheLines) + 4
  val lineBits = 128 + (32 - tagLo)
  val lines = Mem(cacheLines, UInt(lineBits.W))
  val index = a(tagLo - 1, 4)
  val tag = a(31, tagLo)
  val line = lines.read(index)
  val present = RegInit(0.U(cacheLines.W))
  val hit = present(index) && line(lineBits - 1, 128) === tag
  val select = (1.U(cacheLines.W) << index)(cacheLines - 1, 0)
  io.mem_valid := io.valid && ram && (write || !hit)

  // The memory response is tagged separately from the current lookup.
  // Merge a write invalidation and a refill into one valid-bit update.
  // A write to the returning sector cancels the fill. If only the indices
  // alias, installing the other tag safely evicts the previous entry.
  val returning = io.refill_address
  val refillIndex = returning(tagLo - 1, 4)
  val refillSelect = (1.U(cacheLines.W) << refillIndex)(cacheLines - 1, 0)
  val invalidate = io.mem_valid && io.mem_ready && write
  val discard = invalidate && returning(31, 4) === a(31, 4)
  val cleared = Mux(invalidate && hit, present & ~select, present)
  when (io.refill_valid && !discard) {
    lines.write(refillIndex, Cat(returning(31, tagLo), io.mem_rdata))
    present := cleared | refillSelect
  } .elsewhen (invalidate && hit) {
    present := cleared
  }
  io.device_valid := io.valid && device
  io.ready := !io.mem_valid || io.mem_ready
  io.rdata := Mux(ram, Mux(hit, line(127, 0), io.mem_rdata),
    Mux(rom, bootData, io.device_rdata))
  io.error := Mux(ram, io.mem_valid && io.mem_error,
    Mux(rom, write, !device || io.device_error))
}
