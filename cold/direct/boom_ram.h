// Lower Chisel Mem and SyncReadMem directly to CIRCT Seq memories.
#pragma once
#include "native_hw.h"
#include <numeric>

namespace direct::boom {

// All leaf arrays have the same order (most significant leaf first).
// The port enable guards the access. Each write mask additionally guards
// one leaf's assignment. An omitted enable or mask denotes constant true.
struct RamPort {
  bool read, write;
  mlir::Value clock, addr, enable;
  std::vector<mlir::Value> data, mask;
};

inline std::vector<std::vector<mlir::Value>>
memory(mlir::ImplicitLocOpBuilder &b, llvm::StringRef name, int depth,
       bool sync, int ruw, llvm::ArrayRef<int> widths,
       llvm::ArrayRef<RamPort> ports) {
  using namespace circt;
  using mlir::Value;
  auto collision = seq::symbolizeRUW(ruw);
  if (depth < 1 || !collision || (!sync && ruw))
    native::unsupported("invalid memory parameters: " + name);
  unsigned width = 0;
  llvm::SmallVector<unsigned> leaves;
  for (unsigned i = 0; i < widths.size(); ++i) {
    if (!widths[i])
      continue;
    native::checked(widths[i]);
    width = native::checked(int64_t(width) + widths[i]);
    leaves.push_back(i);
  }
  std::vector<std::vector<Value>> results(ports.size());
  // Seq uses equal-sized mask lanes. Only split at boundaries where a
  // write port can distinguish adjacent leaves. For example, a complete
  // queue enqueue has one enable even if its payload has hundreds of fields.
  unsigned lane = width;
  for (auto [index, port] : llvm::enumerate(ports)) {
    if (port.read == port.write)
      native::unsupported("expected separate read and write ports: " + name);
    if (port.read) {
      results[index].resize(widths.size());
      continue;
    }
    if (port.data.size() != widths.size() ||
        (!port.mask.empty() && port.mask.size() != widths.size()))
      native::unsupported("incomplete memory write: " + name);
    unsigned offset = 0;
    Value previous;
    for (auto i : leaves) {
      if (!port.data[i] || !port.data[i].getType().isInteger(widths[i]))
        native::unsupported("memory write width mismatch: " + name);
      if (!port.mask.empty() && port.mask[i] != previous) {
        lane = std::gcd(lane, offset);
        previous = port.mask[i];
      }
      offset += widths[i];
    }
  }
  if (!width || ports.empty())
    return results;

  std::optional<uint32_t> lanes;
  if (lane != width)
    lanes = width / lane;
  auto type = seq::FirMemType::get(b.getContext(), depth, width, lanes);
  auto mem = seq::FirMemOp::create(b, type, sync ? 1 : 0, 1, *collision,
                                   seq::WUW::PortOrder, b.getStringAttr(name),
                                   {}, {}, {}, {});
  auto constant = [&](unsigned w, bool ones = false) -> Value {
    return hw::ConstantOp::create(b, ones ? llvm::APInt::getAllOnes(w)
                                          : llvm::APInt(w, 0));
  };
  auto concat = [&](llvm::ArrayRef<Value> pieces, unsigned w) -> Value {
    if (pieces.size() == 1)
      return pieces.front();
    return comb::ConcatOp::create(b, b.getIntegerType(w), pieces);
  };
  const unsigned addrWidth = std::max(1U, llvm::Log2_64_Ceil(depth));
  for (auto [index, port] : llvm::enumerate(ports)) {
    Value addr = port.addr;
    if (depth == 1) {
      addr = constant(1);
    } else {
      if (!addr || !mlir::isa<mlir::IntegerType>(addr.getType()))
        native::unsupported("invalid memory address: " + name);
      unsigned n = addr.getType().getIntOrFloatBitWidth();
      if (n < addrWidth)
        addr = comb::ConcatOp::create(b, constant(addrWidth - n), addr);
      if (n > addrWidth)
        addr = comb::ExtractOp::create(b, addr, 0, addrWidth);
    }
    if (!port.clock || !mlir::isa<seq::ClockType>(port.clock.getType()) ||
        (port.enable && !port.enable.getType().isInteger(1)))
      native::unsupported("invalid memory clock or enable: " + name);
    if (port.read) {
      Value row =
          seq::FirMemReadOp::create(b, mem, addr, port.clock, port.enable);
      unsigned lo = width;
      for (auto i : leaves) {
        lo -= widths[i];
        results[index][i] =
            leaves.size() == 1
                ? row
                : comb::ExtractOp::create(b, row, lo, widths[i]).getResult();
      }
      continue;
    }
    llvm::SmallVector<Value> data, mask;
    Value enable = port.enable;
    unsigned offset = 0;
    for (auto i : leaves) {
      data.push_back(port.data[i]);
      if (port.mask.empty())
        continue;
      Value bit = port.mask[i];
      if (bit && !bit.getType().isInteger(1))
        native::unsupported("invalid memory write mask: " + name);
      // A leaf can span several mask lanes or share one with its neighbor.
      unsigned end = offset + widths[i];
      unsigned count = end / lane - offset / lane;
      offset = end;
      if (!count)
        continue;
      if (!lanes) {
        if (bit && bit != enable)
          enable =
              enable ? comb::AndOp::create(b, enable, bit).getResult() : bit;
      } else if (!bit) {
        mask.push_back(constant(count, true));
      } else {
        mask.push_back(
            count == 1 ? bit
                       : comb::ReplicateOp::create(b, bit, count).getResult());
      }
    }
    seq::FirMemWriteOp::create(b, mem, addr, port.clock, enable,
                               concat(data, width),
                               mask.empty() ? Value{} : concat(mask, *lanes));
  }
  return results;
}
} // namespace direct::boom
