// Native equivalent of the power-of-two, unpipelined chisel3.util.Queue.
// The order of the operations and names is observable in Chisel's event stream.
#include "queue.h"
#include <bit>

namespace native::upstream {
namespace {
string literal(unsigned n, unsigned width) {
  return to_string(n) + ".U(" + to_string(width) + ".W)";
}

void queue(Program &p, const string &key, const string &payload,
           const string &decoupled, unsigned depth) {
  require(depth >= 2 && std::has_single_bit(depth) && depth <= 65536,
          "Queue requires a power-of-two depth in [2,65536]");
  unsigned ptrWidth = std::bit_width(depth - 1);
  auto io = key + "_IO";
  auto &cls = p.classes.at(key);
  const auto &channel = p.bundles.at(decoupled);
  using program_detail::field;
  using program_detail::word;
  auto bit = parseType("U1", p.bundles).encoded;
  auto data = parseType(payload, p.bundles).encoded;
  auto expected = char(6) + word(3) + field("ready", true) + bit +
                  field("valid", false) + bit + field("bits", false) + data;
  require(channel.encoded == expected, "expected DecoupledIO of " + payload);
  if (!cls.ports.empty()) {
    // A shared specialization must have the same payload and count range.
    auto interface = char(6) + word(3) + field("enq", true) + expected +
                     field("deq", false) + expected + field("count", false) +
                     char(1) + word(ptrWidth + 1);
    require(p.bundles.contains(io) && p.bundles.at(io).encoded == interface,
            "inconsistent Queue specialization " + key);
    return;
  }
  record(p, io,
         {"flip enq: " + decoupled, "deq: " + decoupled,
          "count: " + bits(ptrWidth + 1)});
  Module q(p, key, key, "io", io);
  auto reg = [&](const string &id, unsigned width) {
    q.def(id, "RegInit(" + bits(width) + ", clock, reset, " +
                  literal(0, width) + ")");
  };
  auto zero = literal(0, 1);
  q.def("ram", "Mem(" + to_string(depth) + ", " + payload + ")");
  reg("enq_ptr_value", ptrWidth);
  reg("deq_ptr_value", ptrWidth);
  reg("maybe_full", 1);
  q.def("ptr_match", "eq(enq_ptr_value, deq_ptr_value)");
  q.def("_empty_T", "eq(maybe_full, " + zero + ")");
  q.def("empty", "and(ptr_match, _empty_T)");
  q.def("full", "and(ptr_match, maybe_full)");

  for (const string direction : {"enq", "deq"}) {
    auto port = "io." + direction;
    auto fire = "do_" + direction;
    auto tmp = "_" + fire + "_T";
    q.def(tmp, "and(" + port + ".ready, " + port + ".valid)");
    q.def(fire, "Wire(U1)");
    q.assign(fire, tmp);
  }

  // Power-of-two counters wrap through truncation. Retain Counter's wrap
  // signal even though this client only consumes the next pointer.
  for (unsigned i = 0; i < 2; ++i) {
    string direction = i ? "deq" : "enq";
    auto ptr = direction + "_ptr_value";
    q.emit("when (do_" + direction + ") {");
    if (!i) {
      q.def("MPORT", "memPort(ram, infer, " + ptr + ", clock)");
      q.assign("MPORT", "io.enq.bits");
    }
    q.def(numbered("wrap", i),
          "eq(" + ptr + ", " + literal(depth - 1, ptrWidth) + ")");
    auto sum = numbered("_value_T", 2 * i);
    auto next = numbered("_value_T", 2 * i + 1);
    q.def(sum, "add(" + ptr + ", " + literal(1, 1) + ")");
    q.def(next, "tail(" + sum + ", 1)");
    q.assign(ptr, next);
    q.emit("}");
  }
  // On simultaneous transfers the occupancy, including maybe_full, holds.
  q.def("_T", "neq(do_enq, do_deq)");
  q.emit("when (_T) {");
  q.assign("maybe_full", "do_enq");
  q.emit("}");
  q.emit("when (" + zero + ") {");
  q.assign("enq_ptr_value", literal(0, ptrWidth));
  q.assign("deq_ptr_value", literal(0, ptrWidth));
  q.assign("maybe_full", zero);
  q.emit("}");
  for (const string path : {"deq.valid", "enq.ready"}) {
    string name = path == "deq.valid" ? "_io_deq_valid_T" : "_io_enq_ready_T";
    string condition = path == "deq.valid" ? "empty" : "full";
    q.def(name, "eq(" + condition + ", " + zero + ")");
    q.assign("io." + path, name);
  }
  q.def("io_deq_bits_MPORT", "memPort(ram, infer, deq_ptr_value, clock)");
  q.assign("io.deq.bits", "io_deq_bits_MPORT");
  q.def("_ptr_diff_T", "sub(enq_ptr_value, deq_ptr_value)");
  q.def("ptr_diff", "tail(_ptr_diff_T, 1)");
  q.def("_io_count_T", "and(maybe_full, ptr_match)");
  q.def("_io_count_T_1",
        "mux(_io_count_T, " + literal(depth, ptrWidth + 1) + ", " + zero + ")");
  q.def("_io_count_T_2", "or(_io_count_T_1, ptr_diff)");
  q.assign("io.count", "_io_count_T_2");
}
} // namespace

void enqueue(Module &m, const string &instance, const string &className,
             const string &payloadType, const string &decoupledType,
             const string &src, const string &dst, unsigned depth) {
  queue(m.program, className, payloadType, decoupledType, depth);
  m.instantiate(instance, className);
  auto enq = instance + ".io.enq";
  auto deq = instance + ".io.deq";
  m.assign(enq + ".valid", src + ".valid");
  if (m.program.bundles.contains(payloadType))
    m.connect(payloadType, enq + ".bits", src + ".bits");
  else
    m.assign(enq + ".bits", src + ".bits");
  m.assign(src + ".ready", enq + ".ready");
  // Decoupled <> uses a bulk assignment for bits, and flips ready.
  m.assign(dst + ".bits", deq + ".bits");
  m.assign(dst + ".valid", deq + ".valid");
  m.assign(deq + ".ready", dst + ".ready");
}
} // namespace native::upstream
