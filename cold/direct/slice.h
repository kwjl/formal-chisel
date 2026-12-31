// Typed combinational view of a hardware hierarchy at one active edge.
// Called after Slang/CIRCT lowering. Paths name ports, instance pins,
// named registers or preserved SSA names. The only unconstrained values
// are the explicit input cuts. A new dependency fails closed.
// A lowered module may be inspected by hundreds of views and thousands of
// paths in one translation. Index its immutable names once, leaving cuts,
// visited nodes, clock checks and copied values private to each instance.
// The StringRefs refer to attributes in the source MLIR context.
struct SliceNames {
  struct Port {
    unsigned index;
    bool input;
  };
  using Symbols = llvm::DenseMap<StringRef, Operation *>;
  llvm::DenseMap<StringRef, Port> ports;
  Symbols instances, values, registers;

  // Record ambiguity, but report it only for a selected name. A register
  // may also carry its own name hint and must count as one definition.
  static void record(Symbols &table, StringRef name, Operation *op) {
    if (name.empty())
      return;
    auto [it, fresh] = table.try_emplace(name, op);
    if (!fresh && it->second != op)
      it->second = nullptr;
  }

  explicit SliceNames(hw::HWModuleOp mod) {
    auto type = mod.getModuleType();
    for (unsigned i = 0; i < type.getNumInputs(); ++i)
      ports.try_emplace(type.getInputName(i), Port{i, true});
    for (unsigned i = 0; i < type.getNumOutputs(); ++i)
      ports.try_emplace(type.getOutputName(i), Port{i, false});
    auto hintName = StringAttr::get(mod.getContext(), "sv.namehint");
    for (auto &op : *mod.getBodyBlock()) {
      if (auto inst = dyn_cast<hw::InstanceOp>(op))
        record(instances, inst.getInstanceName(), &op);
      StringRef name;
      if (auto reg = dyn_cast<seq::FirRegOp>(op))
        name = reg.getName();
      else if (auto sig = dyn_cast<llhd::SignalOp>(op))
        name = sig.getName().value_or(StringRef{});
      if (!name.empty()) {
        record(values, name, &op);
        record(registers, name, &op);
      }
      if (auto hint = op.getAttrOfType<StringAttr>(hintName))
        record(values, hint.getValue(), &op);
    }
  }
};

using SliceIndex = llvm::DenseMap<Operation *, SliceNames>;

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

  SliceIndex &index;
  const SliceNames &names(Scope *s) {
    return index.try_emplace(s->mod, s->mod).first->second;
  }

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
      const auto &instances = names(s).instances;
      auto it = instances.find(head);
      if (it == instances.end())
        fail("missing slice instance " + head);
      if (!it->second)
        fail("ambiguous slice instance " + head);
      s = child(s, cast<hw::InstanceOp>(it->second));
      name = tail;
    }
    const auto &table = names(s);
    if (!next) {
      auto pin = table.ports.find(name);
      if (pin != table.ports.end()) {
        auto *block = s->mod.getBodyBlock();
        auto [i, input] = pin->second;
        if (input)
          return {s, block->getArgument(i)};
        return s->parent ? Endpoint{s->parent, s->instance.getResult(i)}
                         : Endpoint{s, block->getTerminator()->getOperand(i)};
      }
    }
    const auto &symbols = next ? table.registers : table.values;
    auto it = symbols.find(name);
    if (it == symbols.end())
      fail("missing slice signal " + name);
    Operation *op = it->second;
    if (!op || op->getNumResults() != 1)
      fail("ambiguous slice signal " + name);
    if (auto sig = dyn_cast<llhd::SignalOp>(op); sig && sig.getName() == name) {
      Value read;
      for (auto *user : sig.getResult().getUsers())
        if (auto probe = dyn_cast<llhd::ProbeOp>(user)) {
          if (read)
            fail("ambiguous LLHD probe " + name);
          read = probe.getResult();
        }
      if (!read)
        fail("expected one named LLHD probe " + name);
      return {s, read, next};
    }
    return {s, op->getResult(0), next};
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
        if (!s->instance)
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

  // Resolve constant data through unchanged pins. Do not follow a cut:
  // the caller quantifies its replacement independently, even if the
  // actual driver is constant. Bounded lookup also stops hierarchy loops.
  IntegerAttr literal(Scope *s, Value v, unsigned fuel = 32) {
    if (!fuel || s->copies.count(v))
      return {};
    if (auto c = v.getDefiningOp<hw::ConstantOp>())
      return c.getValueAttr();
    if (auto arg = dyn_cast<BlockArgument>(v)) {
      if (s->parent && arg.getOwner() == s->mod.getBodyBlock())
        return literal(s->parent, s->instance.getOperand(arg.getArgNumber()), fuel - 1);
    } else if (auto inst = v.getDefiningOp<hw::InstanceOp>()) {
      auto *inside = child(s, inst);
      auto *term = inside->mod.getBodyBlock()->getTerminator();
      return literal(inside, term->getOperand(cast<OpResult>(v).getResultNumber()), fuel - 1);
    } else if (auto mux = v.getDefiningOp<comb::MuxOp>()) {
      auto a = literal(s, mux->getOperand(1), fuel - 1);
      if (a && a == literal(s, mux->getOperand(2), fuel - 1))
        return a;
    }
    return {};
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
    } else if (v.getDefiningOp<comb::MuxOp>() && literal(s, v)) {
      result = hw::ConstantOp::create(b, v.getLoc(), literal(s, v).getValue());
    } else {
      auto *op = v.getDefiningOp();
      if (auto reg = dyn_cast<seq::FirRegOp>(op))
        fail("undeclared slice register " + reg.getName());
      if (op->getNumResults() != 1 || op->getNumRegions() ||
          (!isa<hw::ConstantOp, hw::AggregateConstantOp, hw::BitcastOp,
                hw::ArrayGetOp, hw::ArrayCreateOp, hw::ArrayInjectOp>(op) &&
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
  HardwareSlice(ModuleOp mod, const Options &opt, ModuleOp dst, SliceIndex &shared)
      : index(shared), design(mod), root(mod.lookupSymbol<hw::HWModuleOp>(opt.top)),
        b(mod.getContext()) {
    if (!root.mod || !root.mod.getParameters().empty() || !opt.inputs ||
        !opt.outputs || opt.outputs->empty() || opt.transition ||
        opt.select || opt.observe || opt.watchRow)
      fail("slice requires a specialized module and explicit input/output lists");

    if (auto it = opt.anchors.find(opt.top); it != opt.anchors.end()) {
      auto [parent, instance] = it->second;
      Scope wrapper(mod.lookupSymbol<hw::HWModuleOp>(parent));
      if (!wrapper.mod || !wrapper.mod.getParameters().empty())
        fail("missing or unspecialized slice wrapper " + parent);
      auto *op = names(&wrapper).instances.lookup(instance);
      if (!op || cast<hw::InstanceOp>(op).getModuleName() != opt.top)
        fail("expected " + parent + "." + instance + " to instantiate " + opt.top);
      // The wrapper can read a preserved wire through a probe. It must
      // never supply a hidden constant or data operand to the DUT view.
      // Give wireDriver the actual users, but keep root.parent null.
      root.instance = cast<hw::InstanceOp>(op);
      if (!root.instance.getParameters().empty())
        fail("unspecialized slice anchor");
      for (Value operand : root.instance.getOperands())
        if (isa<seq::ClockType>(operand.getType()) && !isa<BlockArgument>(operand))
          fail("derived clock on slice anchor");
    }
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
