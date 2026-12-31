// Constant-only views can be cut at the verified Moore outputs. Avoid
// lowering the entire sequential hierarchy to LLHD just to read them.
// Keep CIRCT's conversion of the constants, including width and X/Z
// handling, and the usual HW slice and Lean interface checks.
#pragma once

static OwningOpRef<ModuleOp> literalViews(ModuleOp src, const Options &opt) {
  llvm::DenseMap<StringRef, llvm::DenseSet<StringRef>> requests;
  auto add = [&](StringRef top, StringRef outputs) {
    SmallVector<StringRef> pins;
    outputs.split(pins, ',');
    for (auto pin : pins)
      requests[top].insert(pin.split(':').first);
  };
  add(opt.top, *opt.outputs);
  for (auto view : opt.views)
    add(view.top.empty() ? opt.top : view.top, view.outputs);

  OpBuilder b(src.getContext());
  OwningOpRef<ModuleOp> dst = ModuleOp::create(src.getLoc());
  for (auto &[top, pins] : requests) {
    auto mod = src.lookupSymbol<moore::SVModuleOp>(top);
    if (!mod)
      return {};
    SmallVector<hw::ModulePort> ports;
    SmallVector<moore::ConstantOp> constants;
    unsigned i = 0;
    for (auto port : mod.getModuleType().getPorts()) {
      if (port.dir != hw::ModulePort::Output)
        continue;
      auto v = mod.getOutputs()[i++];
      if (!port.name || !pins.contains(port.name.getValue()))
        continue;
      // Never infer a value from names, the contract or an operand
      // feeding another op. The actual terminator must return a literal.
      auto c = v.getDefiningOp<moore::ConstantOp>();
      if (!c || port.name.getValue().contains('.'))
        return {};
      ports.push_back(port);
      constants.push_back(c);
    }
    // A single hierarchical, missing or nonliteral endpoint requires
    // normal lowering of the untouched design for the whole batch.
    if (ports.empty() || ports.size() != pins.size())
      return {};
    b.setInsertionPointToEnd(dst->getBody());
    auto type = hw::ModuleType::get(src.getContext(), ports);
    auto view = moore::SVModuleOp::create(b, mod.getLoc(), top, type);
    auto &region = view.getBodyRegion();
    if (region.empty())
      b.createBlock(&region);
    auto &body = region.front();
    if (!body.empty() && isa<moore::OutputOp>(body.back()))
      body.back().erase();
    b.setInsertionPointToEnd(&body);
    SmallVector<Value> outputs;
    for (auto c : constants)
      outputs.push_back(b.clone(*c)->getResult(0));
    moore::OutputOp::create(b, mod.getLoc(), outputs);
  }
  if (failed(verify(*dst)))
    fail("invalid constant view");
  return dst;
}
