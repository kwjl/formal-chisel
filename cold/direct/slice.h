// Typed combinational view of a hardware hierarchy at one active edge.
// Called after Slang/CIRCT lowering. Paths name ports, instance pins,
// named registers or preserved SSA names. The only unconstrained values
// are the explicit input cuts. A new dependency fails closed.
class HardwareSlice {
  struct Scope {
    hw::HWModuleOp mod;
    Scope *parent;
    hw::InstanceOp instance;
    llvm::DenseMap<Operation *, std::unique_ptr<Scope>> children;
    llvm::DenseMap<Value, Value> copies;
    llvm::DenseSet<Value> visiting;
    Scope(hw::HWModuleOp m, Scope *p = nullptr, hw::InstanceOp i = {})
        : mod(m), parent(p), instance(i) {}
  };
  struct Endpoint {
    Scope *scope;
    Value value;
    bool next = false;
  };

  ModuleOp design;
  Scope root;
  OpBuilder b;
  Value clock;
  size_t depth = 0;

  void checkClock(Scope *s, Value edge) {
    for (auto *p = s; p->parent; p = p->parent) {
      auto arg = dyn_cast<BlockArgument>(edge);
      if (!arg)
        fail("derived clock in slice");
      edge = p->instance.getOperand(arg.getArgNumber());
    }
    if (!isa<BlockArgument>(edge) || (clock && clock != edge))
      fail("slice requires a single direct clock");
    clock = edge;
  }

#include "clocked_slice.h"

  Scope *child(Scope *scope, hw::InstanceOp inst) {
    auto &ptr = scope->children[inst];
    if (!ptr) {
      auto mod = design.lookupSymbol<hw::HWModuleOp>(inst.getModuleName());
      if (!mod || !inst.getParameters().empty() || !mod.getParameters().empty())
        fail("missing or unspecialized slice instance");
      for (auto *p = scope; p; p = p->parent)
        if (p->mod == mod)
          fail("recursive hardware hierarchy");
      // The selected interface can cut a RAM or FIFO at its pins. Check
      // the clock even if none of its internal registers survive the cut.
      for (Value arg : inst.getOperands())
        if (isa<seq::ClockType>(arg.getType()))
          checkClock(scope, arg);
      ptr = std::make_unique<Scope>(mod, scope, inst);
    }
    return ptr.get();
  }

  Endpoint find(StringRef name) {
    bool next = name.consume_back(".next");
    Scope *s = &root;
    while (name.contains('.')) {
      auto [head, tail] = name.split('.');
      hw::InstanceOp match;
      for (auto inst : s->mod.getBodyBlock()->getOps<hw::InstanceOp>())
        if (inst.getInstanceName() == head) {
          if (match)
            fail("ambiguous slice instance " + head);
          match = inst;
        }
      if (!match)
        fail("missing slice instance " + head);
      s = child(s, match);
      name = tail;
    }
    auto *block = s->mod.getBodyBlock();
    auto type = s->mod.getModuleType();
    if (!next) {
      for (unsigned i = 0; i < type.getNumInputs(); ++i)
        if (type.getInputName(i) == name)
          return {s, block->getArgument(i)};
      for (unsigned i = 0; i < type.getNumOutputs(); ++i)
        if (type.getOutputName(i) == name)
          return s->parent ? Endpoint{s->parent, s->instance.getResult(i)}
                           : Endpoint{s, block->getTerminator()->getOperand(i)};
    }
    Value found;
    for (auto &op : *block) {
      // A surviving LLHD process can leave a named signal and a probe.
      // A next-state request also checks the driving process below.
      if (auto sig = dyn_cast<llhd::SignalOp>(op);
          sig && sig.getName() == name) {
        Value read;
        for (auto probe : sig.getResult().getUsers())
          if (auto prb = dyn_cast<llhd::ProbeOp>(probe)) {
            if (read)
              fail("ambiguous LLHD probe " + name);
            read = prb.getResult();
          }
        if (!read || found)
          fail("expected one named LLHD probe " + name);
        found = read;
        continue;
      }
      auto reg = dyn_cast<seq::FirRegOp>(op);
      auto hint = op.getAttrOfType<StringAttr>("sv.namehint");
      if ((reg && reg.getName() == name) ||
          (!next && hint && hint.getValue() == name)) {
        if (found || op.getNumResults() != 1 || name.empty())
          fail("ambiguous slice signal " + name);
        found = op.getResult(0);
      }
    }
    if (!found)
      fail("missing slice signal " + name);
    return {s, found, next};
  }

  // Hierarchical observation ports keep otherwise optimized-away nets.
  // Accept only a single unconditional wire driver and read-only aliases.
  Value wireDriver(Scope *s, Value wire) {
    auto net = wire.getDefiningOp<llhd::NetOp>();
    if (!net || net.getKind() != llhd::NetKind::Wire)
      fail("expected an observed wire");
    Value data;
    for (auto *user : wire.getUsers()) {
      if (auto a = dyn_cast<llhd::AssignNetOp>(user)) {
        if (data || a.getEnable())
          fail("multiple or conditional observed wire drivers");
        data = a.getValue();
      } else if (auto out = dyn_cast<hw::OutputOp>(user)) {
        if (!s->parent)
          fail("observed net leaves the hierarchy");
        for (auto [pin, operand] : llvm::enumerate(out.getOperands()))
          if (operand == wire)
            for (auto *use : s->instance.getResult(pin).getUsers())
              if (!isa<llhd::ProbeNetOp>(use))
                fail("unexpected use of observed net");
      } else if (!isa<llhd::ProbeNetOp>(user)) {
        fail("unsupported observed wire use");
      }
    }
    if (!data)
      fail("undriven observed wire");
    return data;
  }

  void resolveWire(Scope *&s, Value &wire) {
    while (auto inst = wire.getDefiningOp<hw::InstanceOp>()) {
      s = child(s, inst);
      auto *term = s->mod.getBodyBlock()->getTerminator();
      wire = term->getOperand(cast<OpResult>(wire).getResultNumber());
    }
  }

  Value probe(Scope *s, Value wire) {
    resolveWire(s, wire);
    // Share a cut across all probes of this wire, never across other
    // wires receiving the same value (including a shared constant).
    if (auto known = s->copies.lookup(wire))
      return known;
    return copy(s, wireDriver(s, wire));
  }

  Value copy(Scope *s, Value v) {
    if (auto known = s->copies.lookup(v))
      return known;
    if (!s->visiting.insert(v).second || ++depth > 1024)
      fail("cyclic or excessively deep slice");
    Value result;
    if (auto arg = dyn_cast<BlockArgument>(v); arg && arg.getOwner() != s->mod.getBodyBlock()) {
      result = mergeArgument(s, arg);
    } else if (arg) {
      unsigned i = arg.getArgNumber();
      if (!s->parent)
        fail("undeclared slice input " + s->mod.getModuleType().getInputName(i));
      result = copy(s->parent, s->instance.getOperand(i));
    } else if (v.getDefiningOp<llhd::NetOp>()) {
      result = probe(s, v);
    } else if (auto read = v.getDefiningOp<llhd::ProbeNetOp>()) {
      result = probe(s, read.getNet());
    } else if (auto inst = v.getDefiningOp<hw::InstanceOp>()) {
      auto *inside = child(s, inst);
      auto *term = inside->mod.getBodyBlock()->getTerminator();
      result = copy(inside, term->getOperand(cast<OpResult>(v).getResultNumber()));
    } else {
      auto *op = v.getDefiningOp();
      if (auto reg = dyn_cast<seq::FirRegOp>(op))
        fail("undeclared slice register " + reg.getName());
      if (op->getNumResults() != 1 || op->getNumRegions() ||
          (!isa<hw::ConstantOp, hw::BitcastOp, hw::ArrayGetOp, hw::ArrayInjectOp>(op) &&
           op->getName().getDialectNamespace() != "comb"))
        fail("unsupported slice dependency " + op->getName().getStringRef());
      IRMapping mapping;
      for (auto input : op->getOperands())
        mapping.map(input, copy(s, input));
      result = b.clone(*op, mapping)->getResult(0);
    }
    --depth;
    s->visiting.erase(v);
    s->copies[v] = result;
    return result;
  }

  Value output(Endpoint e) {
    auto *s = e.scope;
    if (!e.next)
      return copy(s, e.value);
    if (auto prb = e.value.getDefiningOp<llhd::ProbeOp>())
      return clockedNext(s, prb);
    auto reg = e.value.getDefiningOp<seq::FirRegOp>();
    if (!reg || reg.getIsAsync() || reg.getPreset())
      fail("slice needs a synchronous register");
    checkClock(s, reg.getClk());
    auto value = copy(s, reg.getNext());
    if (reg.getReset())
      value = comb::MuxOp::create(b, reg.getLoc(), copy(s, reg.getReset()),
                                 copy(s, reg.getResetValue()), value);
    return value;
  }

public:
  HardwareSlice(ModuleOp mod, const Options &opt, ModuleOp dst)
      : design(mod), root(mod.lookupSymbol<hw::HWModuleOp>(opt.top)),
        b(mod.getContext()) {
    if (!root.mod || !root.mod.getParameters().empty() || !opt.inputs ||
        !opt.outputs || opt.outputs->empty() || opt.transition ||
        opt.select || opt.observe || opt.watchRow)
      fail("slice requires a specialized module and explicit input/output lists");

    SmallVector<hw::PortInfo> ports;
    SmallVector<Endpoint> inputs, outputs;
    auto add = [&](StringRef text, bool input) {
      SmallVector<StringRef> pins;
      if (!text.empty())
        text.split(pins, ',');
      for (auto pin : pins) {
        auto [name, bits] = pin.split(':');
        if (name.empty() || (input && name.ends_with(".next")))
          fail("invalid slice port " + name);
        auto endpoint = find(name);
        // A hierarchical observation output can be a probe of a wire.
        // Bind the wire itself so every read sees the same input cut.
        if (input)
          if (auto read = endpoint.value.getDefiningOp<llhd::ProbeNetOp>())
            endpoint.value = read.getNet();
        auto type = endpoint.value.getType();
        if (isa<llhd::NetType>(type)) {
          resolveWire(endpoint.scope, endpoint.value);
          type = wireDriver(endpoint.scope, endpoint.value).getType();
        }
        unsigned expected;
        if (bits.getAsInteger(10, expected) || width(type) != expected)
          fail("slice width mismatch at " + pin);
        ports.push_back({{b.getStringAttr(name), type,
                          input ? hw::ModulePort::Input : hw::ModulePort::Output}});
        (input ? inputs : outputs).push_back(endpoint);
      }
    };
    add(*opt.inputs, true);
    add(*opt.outputs, false);
    auto loc = mod.getLoc();
    b.setInsertionPointToEnd(dst.getBody());
    auto view = hw::HWModuleOp::create(b, loc, b.getStringAttr(opt.top), ArrayRef(ports));
    auto *body = view.getBodyBlock();
    if (!body->empty() && isa<hw::OutputOp>(body->back()))
      body->back().erase();
    b.setInsertionPointToEnd(body);
    for (auto [e, arg] : llvm::zip(inputs, body->getArguments()))
      if (!e.scope->copies.try_emplace(e.value, arg).second)
        fail("duplicate or aliased slice inputs");
    SmallVector<Value> values;
    for (auto e : outputs)
      values.push_back(output(e));
    hw::OutputOp::create(b, loc, values);
    if (failed(verify(dst)))
      fail("invalid hardware slice");
  }
};
