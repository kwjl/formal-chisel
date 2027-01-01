// Translate a verified CIRCT hardware graph directly to a Lean BitVec function.
// The only identifiers supplied to Lean are the checked declaration name and
// positional binders. Neither RTL syntax nor printed MLIR is parsed as text.
#include "circt/Conversion/ImportVerilog.h"
#include "circt/Dialect/Comb/CombOps.h"
#include "circt/Dialect/HW/HWOps.h"
#include "circt/Dialect/Moore/MooreOps.h"
#include "circt/Dialect/Seq/SeqOps.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringSwitch.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/SourceMgr.h"
#include "mlir/Dialect/Func/Extensions/InlinerExtension.h"
#include "mlir/IR/Diagnostics.h"
#include "mlir/IR/Verifier.h"
#include "mlir/Parser/Parser.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Support/Timing.h"
#include "circt/Dialect/LLHD/LLHDOps.h"
#include "circt/Dialect/Verif/VerifDialect.h"
#include "mlir/Dialect/ControlFlow/IR/ControlFlow.h"
#include "mlir/Dialect/ControlFlow/IR/ControlFlowOps.h"
#include "observe.h"
#include "slice_pipeline.h"
#include <bit>
#include <map>
#include <cstdlib>
#include <stdexcept>

using namespace circt;
using namespace mlir;
using std::string;
using std::to_string;

namespace {
[[noreturn]] void fail(const llvm::Twine &msg) {
  throw std::runtime_error(msg.str());
}

unsigned packed(unsigned bits, uint64_t depth) {
  if (!bits || !depth || depth > (1u << 24) / bits)
    fail("invalid or oversized packed vector");
  return bits * depth;
}

unsigned width(Type type) {
  if (auto t = dyn_cast<hw::ArrayType>(type))
    return packed(width(t.getElementType()), t.getNumElements());
  if (auto t = dyn_cast<seq::FirMemType>(type))
    return packed(t.getWidth(), t.getDepth());
  auto t = dyn_cast<IntegerType>(type);
  if (!t || !t.isSignless() || !t.getWidth())
    fail("expected a nonempty signless integer");
  return t.getWidth();
}

struct Options {
  struct View { StringRef name, inputs, outputs, top; };
  SmallVector<View> views;
  struct Anchor { StringRef parent, instance; };
  llvm::DenseMap<StringRef, Anchor> anchors;

  // An anchored root gets its definition from the named elaborated
  // instance. It must still expose the original module's input boundary.
  StringRef entry(StringRef unit) const {
    auto it = anchors.find(unit);
    return it == anchors.end() ? unit : it->second.parent;
  }

  struct Transition { StringRef top, name, inputs, outputs, state, projection; };
  SmallVector<Transition, 2> transitions;
  unsigned linkBytes = 0;
  StringRef links, reference;
  bool mlir = false;
  bool observe = false;
  bool slice = false;
  bool moduleClosure = false;
  bool arrayRegisters = false;
  bool indexedArrays = false;
  bool watchRow = false;
  std::optional<StringRef> select;
  std::vector<string> parameters;
  bool transition = false;
  bool signature = false;
  bool replay = false;
  bool sourceSSA = false;
  bool pairedReplay = false;
  bool stateLayout = false;
  bool memoryInputs = false;
  bool live = false;
  std::optional<StringRef> inputs, outputs, state;
  StringRef top, name, path = "-";

  Options(int argc, const char *const *argv) {
    int n = 1;
    auto next = [&]() -> StringRef {
      if (n >= argc)
        fail("missing argument");
      return argv[n++];
    };
    while (n < argc && StringRef(argv[n]).starts_with("--")) {
      auto key = next();
      if (key == "--mlir")
        mlir = true;
      else if (key == "--slice")
        slice = true;
      else if (key == "--module-closure")
        moduleClosure = true;
      else if (key == "--topology")
        reference = next();
      else if (key == "--links") {
        links = next();
        if (next().getAsInteger(10, linkBytes) || !linkBytes)
          fail("expected a nonempty pin map");
      } else if (key == "--view")
        views.push_back({next(), next(), next(), {}});
      else if (key == "--root-instance") {
        auto unit = next(), parent = next(), instance = next();
        if (unit.empty() || parent.empty() || instance.empty() || parent == unit ||
            !anchors.try_emplace(unit, Anchor{parent, instance}).second)
          fail("invalid or repeated slice anchor");
      } else if (key == "--view-at") {
        auto topName = next();
        if (topName.empty())
          fail("missing hierarchy for view");
        views.push_back({next(), next(), next(), topName});
      }
      else if (key == "--transition-at")
        transitions.push_back({next(), next(), next(), next(), next(), next()});
      else if (key == "--watch-row")
        watchRow = true;
      else if (key == "--array-registers")
        arrayRegisters = true;
      else if (key == "--indexed-arrays")
        indexedArrays = true;
      else if (key == "--select-ports")
        select = next();
      else if (key == "--parameter")
        parameters.push_back(next().str());
      else if (key == "--observe")
        observe = true;
      else if (key == "--transition")
        transition = true;
      else if (key == "--signature")
        signature = true;
      else if (key == "--paired-replay")
        pairedReplay = true;
      else if (key == "--replay" || key == "--source-ssa") {
        if (replay) fail("choose one of --replay and --source-ssa");
        replay = true;
        sourceSSA = key == "--source-ssa";
      } else if (key == "--state-layout")
        stateLayout = true;
      else if (key == "--memory-inputs")
        memoryInputs = true;
      else if (key == "--live")
        live = true;
      else if (key == "--inputs")
        inputs = next();
      else if (key == "--outputs")
        outputs = next();
      else if (key == "--state")
        state = next();
      else
        fail("unknown option " + key);
    }
    top = next();
    name = next();
    if (n < argc)
      path = next();
    if (n != argc || top.empty() || (state && !transition))
      fail("usage: circt-lean [--mlir] [--slice] [--root-instance module parent instance] [--observe] [--watch-row] [--transition] [--signature] [--replay | --source-ssa | --paired-replay] [--state-layout] [--live] [--inputs a:8,b:8] "
           "[--array-registers] [--indexed-arrays] [--outputs y:8] [--state q:8] Top leanName [file]");
    if (stateLayout && !signature)
      fail("--state-layout requires --signature");
    if (memoryInputs && (!transition || !stateLayout))
      fail("--memory-inputs requires --transition --signature --state-layout");
    if (pairedReplay && (!signature || replay))
      fail("--paired-replay requires --signature and both export modes");
    if (replay && (!signature || stateLayout))
      fail("--replay requires --transition --signature without --state-layout");
    if (moduleClosure && (mlir || linkBytes || !reference.empty() || signature ||
                          !parameters.empty()))
      fail("module closure only supports plain SystemVerilog proofs");
    for (auto [unit, anchor] : anchors)
      if (!slice || mlir || linkBytes || !parameters.empty() || anchors.contains(anchor.parent) ||
          (unit != top && llvm::none_of(views, [&](auto v) { return v.top == unit; })))
        fail("expected a plain SystemVerilog slice root for " + unit);
    if (!views.empty() && !slice)
      fail("additional views require --slice");
    if (!transitions.empty() && (!transition || slice || observe || signature || select ||
                                 arrayRegisters || !parameters.empty() || !state))
      fail("additional transitions require compatible complete transition contracts");
    if (signature && (!transition || slice || watchRow || observe || select ||
                      indexedArrays || inputs || outputs || state))
      fail("--signature requires an unprojected --transition");
    auto validate = [](StringRef s) {
      if (s.empty() || !llvm::isAlpha(s.front()) ||
          !llvm::all_of(s, [](char ch) { return llvm::isAlnum(ch) || ch == '_'; }))
        fail("invalid Lean declaration name");
    };
    validate(name);
    if (!reference.empty() && (mlir || slice || transition || observe || select ||
                              reference == top || !inputs.value_or("").empty() ||
                              !outputs.value_or("").empty()))
      fail("topology requires distinct complete SystemVerilog modules");
    if (linkBytes) {
      validate(links);
      if (!slice)
        fail("pin maps require --slice");
    }
    for (auto v : views)
      validate(v.name);
    llvm::DenseSet<StringRef> labels{name};
    for (auto v : transitions) {
      validate(v.name);
      if (v.top.empty() || !labels.insert(v.name).second ||
          (v.projection != "plain" && v.projection != "indexed" && v.projection != "watch"))
        fail("invalid transition root, duplicate label or unknown projection");
    }
  }
};

#include "module_closure.h"
#include "literal_slice.h"
#include "slice.h"
#include "links.h"
#include "topology.h"

struct Port {
  StringRef name;
  Value value;
};

#include "state_layout.h"

// Full transition equivalence uses a nominal ABI, including hierarchical
// register names. Report the same order used for the Lean definition.
llvm::json::Array signaturePins(SmallVectorImpl<Port> &ports) {
  llvm::sort(ports, [](Port a, Port b) { return a.name < b.name; });
  StringRef last;
  llvm::json::Array pins;
  for (auto p : ports) {
    if (p.name.empty() || p.name.ends_with(".") || p.name == last)
      fail("unnamed or duplicate hardware port or register");
    pins.emplace_back(llvm::json::Array{p.name, width(p.value.getType())});
    last = p.name;
  }
  return pins;
}

// If given, the interface is an exact name/width contract and an ABI order.
void order(SmallVectorImpl<Port> &actual, std::optional<StringRef> contract) {
  if (!contract)
    return;
  SmallVector<StringRef> pins;
  if (!contract->empty())
    contract->split(pins, ',');
  if (actual.size() != pins.size())
    fail("unexpected proof interface size");
  llvm::DenseMap<StringRef, Value> byName;
  for (auto p : actual)
    if (p.name.empty() || !byName.try_emplace(p.name, p.value).second)
      fail("unnamed or duplicate hardware port");
  actual.clear();
  for (auto pin : pins) {
    auto [name, text] = pin.split(':');
    unsigned bits;
    auto v = byName.lookup(name);
    if (!v || text.getAsInteger(10, bits) || width(v.getType()) != bits)
      fail("unexpected proof interface at " + pin);
    actual.push_back({name, v});
    byName.erase(name);
  }
}

struct Term {
  string text;
  bool boolean = false;
};

struct Register {
  Value next, reset, resetValue, enable;
};

class Translation {
  const Options &opt;
  struct Replay;
  string replay(bool sourceSSA);
  llvm::DenseMap<Value, Term> refs;
  llvm::DenseSet<Value> pending;
  llvm::DenseMap<Value, Register> regs;
  SmallVector<Port> inputs, outputs, state;
  llvm::DenseMap<Value, seq::FirMemWriteOp> writes;
  llvm::DenseMap<StringRef, hw::HWModuleOp> modules;
  llvm::DenseSet<StringRef> active;
  SmallVector<OwningOpRef<hw::HWModuleOp>> clones;
  llvm::DenseMap<Value, Value> wires;
  SmallVector<Operation *> graph;
  Value clk;
  string path;
  Block projection;
  llvm::DenseSet<Operation *> projected;
  struct Lane {
    unsigned low;
    Value enable, data;
  };
  struct Row {
    Value data, index, address;
    SmallVector<Lane> lanes;
  } row;
  llvm::DenseMap<Value, Row> splitMemories;
  llvm::DenseMap<Value, Value> otherRows;
  llvm::DenseSet<Value> used;
  StateLayout layout;


  // Instance ports are edges, not function calls. In particular a child's
  // registered output may legally feed its own input through the parent.
  Value source(Value v) const {
    for (unsigned depth = 0; auto w = wires.lookup(v); ++depth) {
      if (depth >= 1024)
        fail("cyclic or excessively deep port connection");
      v = w;
    }
    return v;
  }

  // Split array drivers are valid only if their assigned slices partition
  // the entire word and they preserve all other bits at the same address.
  Value splitDrivers(llhd::SignalOp signal, Row &target) {
    Value probe;
    SmallVector<seq::FirRegOp> drivers;
    if (target.data || !clk || signal.getInit())
      fail("expected an uninitialized split RAM");
    projected.insert(signal);
    for (auto *user : signal.getResult().getUsers()) {
      projected.insert(user);
      if (auto rd = dyn_cast<llhd::ProbeOp>(user)) {
        if (probe)
          fail("expected a single shared array probe");
        probe = rd.getResult();
      } else if (auto wr = dyn_cast<llhd::AssignOp>(user)) {
        auto r = wr.getValue().getDefiningOp<seq::FirRegOp>();
        if (!r || wr.getEnable() || r.getPreset() || r.getReset() || r.getIsAsync() ||
            source(r.getClk()) != clk)
          fail("expected direct synchronous split RAM drivers");
        drivers.push_back(r);
      } else {
        fail("unsupported RAM driver or probe");
      }
    }
    if (!probe || drivers.empty() || !isa<hw::ArrayType>(probe.getType()))
      fail("expected a split array memory");
    auto t = cast<hw::ArrayType>(probe.getType());
    if (!isa<IntegerType>(t.getElementType()))
      fail("expected integer rows in a split RAM");
    unsigned bits = width(t.getElementType());
    if (!llvm::isPowerOf2_64(t.getNumElements()) || t.getNumElements() < 2)
      fail("expected a power-of-two RAM depth");
    for (auto r : drivers) {
      auto mux = r.getNext().getDefiningOp<comb::MuxOp>();
      if (!mux || mux.getFalseValue() != r.getData())
        fail("expected RAM hold mux");
      auto write = mux.getTrueValue().getDefiningOp<hw::ArrayInjectOp>();
      if (!write || write.getInput() != probe ||
          (target.address && write.getIndex() != target.address))
        fail("unexpected RAM update or write address");
      if (!write->hasOneUse() || !mux->hasOneUse())
        fail("split RAM update escapes its driver");
      for (auto *user : r.getData().getUsers()) {
        if (user == mux.getOperation()) continue;
        auto assignment = dyn_cast<llhd::AssignOp>(user);
        if (!assignment || assignment.getSignal() != signal.getResult())
          fail("split RAM register escapes its driver");
      }
      target.address = write.getIndex();
      auto concat = write.getElement().getDefiningOp<comb::ConcatOp>();
      if (!concat)
        fail("expected a partial memory write");
      projected.insert(r);
      projected.insert(mux);
      projected.insert(write);
      if (opt.watchRow) projected.insert(concat);
      unsigned pos = bits;
      bool changed = false;
      for (Value part : concat->getOperands()) {
        pos -= width(part.getType());
        auto ex = part.getDefiningOp<comb::ExtractOp>();
        auto old = ex ? ex->getOperand(0).getDefiningOp<hw::ArrayGetOp>() : nullptr;
        if (old && old->getOperand(0) == probe && old->getOperand(1) == target.address &&
            ex.getLowBit() == pos) {
          if (opt.watchRow) projected.insert(ex);
          continue;
        }
        if (changed)
          fail("expected one replaced memory slice per driver");
        target.lanes.push_back({pos, mux.getCond(), part});
        changed = true;
      }
      if (!changed)
        fail("missing replacement memory slice");
    }
    llvm::sort(target.lanes, [](Lane a, Lane b) { return a.low < b.low; });
    unsigned offset = 0;
    for (auto lane : target.lanes) {
      if (lane.low != offset)
        fail("overlapping or missing memory slices");
      offset += width(lane.data.getType());
    }
    if (offset != bits)
      fail("incomplete memory slice coverage");
    return probe;
  }

  void watch(llhd::SignalOp signal) {
    auto probe = splitDrivers(signal, row);
    auto t = cast<hw::ArrayType>(probe.getType());
    auto loc = signal.getLoc();
    row.data = projection.addArgument(t.getElementType(), loc);
    row.index = projection.addArgument(row.address.getType(), loc);
    inputs.push_back({"watchIndex", row.index});
    addRegister(signal.getName().value_or("ram"), row.data, clk, {});
    // Each off-row read may independently return arbitrary data.
    for (auto &op : *signal->getBlock()) {
      if (!isa<hw::ArrayGetOp>(op) || op.getOperand(0) != probe)
        continue;
      auto v = op.getResult(0);
      if (llvm::all_of(v.getUsers(), [&](Operation *u) { return projected.contains(u); })) {
        projected.insert(&op);
        continue;
      }
      auto arg = projection.addArgument(t.getElementType(), loc);
      auto label = StringAttr::get(signal.getContext(), "otherRow" + to_string(otherRows.size()));
      inputs.push_back({label.getValue(), arg});
      otherRows[v] = arg;
    }
    for (auto *user : probe.getUsers())
      if (!projected.contains(user) && !isa<hw::ArrayGetOp>(user))
        fail("unexpected array observation");
  }

  void expand(hw::HWModuleOp mod) {
    if (!active.insert(mod.getSymName()).second || active.size() > 128)
      fail("recursive or excessively deep instance hierarchy");
    if (!mod.getParameters().empty())
      fail("expected a specialized hardware module");
    auto *block = mod.getBodyBlock();
    if (opt.watchRow || opt.signature)
      for (auto signal : block->getOps<llhd::SignalOp>()) {
        if (opt.watchRow) {
          watch(signal);
          continue;
        }
        // Full transition mode keeps every physical bit and every read.
        // The LLHD probe is the single pre-edge state of all slice drivers.
        Row update;
        auto probe = splitDrivers(signal, update);
        splitMemories.try_emplace(probe, std::move(update));
        addRegister(signal.getName().value_or(""), probe, clk, {});
      }
    llvm::DenseSet<StringRef> names;
    for (auto &op : *block) {
      if (projected.contains(&op))
        continue;
      if (auto inst = dyn_cast<hw::InstanceOp>(op)) {
        auto decl = modules.lookup(inst.getModuleName());
        if (!decl || !inst.getParameters().empty())
          fail("missing or unspecialized hardware child");
        auto name = inst.getInstanceName();
        if (name.empty() || !names.insert(name).second)
          fail("empty or duplicate instance name");
        if (clones.size() >= 65536)
          fail("excessive instance count");
        auto copy = cast<hw::HWModuleOp>(decl->clone());
        clones.emplace_back(copy);
        auto *body = copy.getBodyBlock();
        auto end = dyn_cast<hw::OutputOp>(body->getTerminator());
        if (!end || body->getNumArguments() != inst.getNumOperands() ||
            end.getNumOperands() != inst.getNumResults())
          fail("invalid hardware child interface");
        for (auto [arg, input] : llvm::zip(body->getArguments(), inst.getOperands()))
          wires[arg] = input;
        for (auto [result, output] : llvm::zip(inst.getResults(), end.getOperands()))
          wires[result] = output;
        auto n = path.size();
        path += name.str() + ".";
        if (opt.stateLayout) layout.observe(mod, inst, copy, path);
        // Keep the elaborated port connections, including aliases and
        // constants. Read them after the normal result tuple so that they
        // use exactly the same SSA namespace as the surrounding controller.
        auto base = state.size();
        expand(copy);
        if (opt.memoryInputs) {
          for (size_t j = base; j < state.size(); ++j) {
            if (state[j].name != path + "Memory") continue;
            auto type = copy.getModuleType();
            for (auto [i, arg] : llvm::enumerate(inst.getOperands())) {
              if (isa<seq::ClockType>(arg.getType())) continue;
              memoryInputs.push_back({path, copy.getSymName(), type.getInputName(i), arg});
            }
          }
        }
        path.resize(n);
      } else {
        collect(op);
      }
    }
    active.erase(mod.getSymName());
  }

  string body;
  size_t serial = 0;
  // In the paired transition ABI, record the exact Lean type of each
  // shared let in declaration order. Bool is distinct from BitVec 1.
  llvm::json::Array letWidths;
  struct MemoryInput {
    string path;
    StringRef module, name;
    Value wire;
  };
  std::vector<MemoryInput> memoryInputs;

  void addRegister(StringRef name, Value q, Value clock, Register reg) {
    if (!opt.transition || !clk || clk != source(clock))
      fail("state requires --transition and one direct positive-edge clock");
    if (bool(reg.reset) != bool(reg.resetValue))
      fail("incomplete register reset");
    auto label = StringAttr::get(q.getContext(), path + name.str());
    state.push_back({label.getValue(), q});
    regs[q] = reg;
  }

  // Unpruned combinational children may still expose the Chisel clock
  // pin. Follow every forwarded port until a provably unused argument.
  // A read as data, including forwarding to a module output, is illegal.
  void checkClockUses(Value value) {
    SmallVector<Value> todo{value};
    llvm::DenseSet<Value> seen;
    while (!todo.empty()) {
      Value v = todo.pop_back_val();
      if (!seen.insert(v).second) continue;
      for (auto &use : v.getUses()) {
        auto *user = use.getOwner();
        auto *parent = user->getParentOp();
        if (parent && parent->getName().getStringRef() == "llhd.process")
          continue; // The monitor-only check below validates the process.
        auto inst = dyn_cast<hw::InstanceOp>(user);
        if (!opt.signature || !inst) fail("data use of clock");
        auto child = modules.lookup(inst.getModuleName());
        if (!child || use.getOperandNumber() >= child.getBodyBlock()->getNumArguments())
          fail("unresolved clock connection");
        todo.push_back(child.getBodyBlock()->getArgument(use.getOperandNumber()));
      }
    }
  }

  void collect(Operation &op) {
    // Assertion monitors in synthesized RTL have no outputs. Only permit
    // local control flow, waits and predicates. Never assume the assertion,
    // discard a drive, or mistake an unlowered logic process for a monitor.
    auto kind = op.getName().getStringRef();
    if (kind == "llhd.process" && !op.getNumResults()) {
      bool assertion = false;
      op.walk([&](Operation *nested) {
        if (nested == &op) return;
        auto name = nested->getName();
        auto k = name.getStringRef();
        if (k == "verif.assert")
          assertion = true;
        else if (k != "llhd.wait" && k != "cf.br" && k != "cf.cond_br" &&
                 k != "hw.constant" && name.getDialectNamespace() != "comb")
          fail("unsupported process effect " + k);
      });
      if (!assertion)
        fail("expected assertion-only process");
      return;
    }
    if (kind == "seq.from_clock") {
      checkClockUses(op.getResult(0));
      return;
    }
    graph.push_back(&op);
    if (auto mem = dyn_cast<seq::FirMemOp>(op)) {
      Value q = mem.getMemory();
      auto info = mem.getMemory().getType();
      if (!opt.transition || !clk || mem.getInit() || mem.getReadLatency() != 0 ||
          mem.getWriteLatency() != 1 || mem.getRuw() == seq::RUW::New ||
          info.getDepth() < 2)
        fail("expected uninitialized memory with latency 0/1");
      if (!opt.signature && !llvm::isPowerOf2_64(info.getDepth()))
        fail("expected a power-of-two memory outside a full transition miter");
      for (auto *user : q.getUsers()) {
        if (auto rd = dyn_cast<seq::FirMemReadOp>(user)) {
          if (rd.getEnable() || source(rd.getClk()) != clk)
            fail("expected a direct, always-enabled memory read");
        } else if (auto wr = dyn_cast<seq::FirMemWriteOp>(user)) {
          if (wr.getMask() || source(wr.getClk()) != clk ||
              !writes.try_emplace(q, wr).second)
            fail("expected a single unmasked memory write port");
        } else {
          fail("unsupported memory port");
        }
      }
      addRegister(mem.getName().value_or("mem"), q, clk, {});
    } else if (isa<seq::FirMemReadOp, seq::FirMemWriteOp>(op)) {
      if (!op.getOperand(0).getDefiningOp<seq::FirMemOp>())
        fail("expected a local FIRRTL memory");
    } else if (auto r = dyn_cast<seq::FirRegOp>(op)) {
      if (r.getIsAsync() || r.getPreset())
        fail("asynchronous reset or preset");
      addRegister(r.getName(), r.getData(), r.getClk(),
                  {r.getNext(), r.getReset(), r.getResetValue(), {}});
    } else if (auto r = dyn_cast<seq::CompRegOp>(op)) {
      if (r.getInitialValue())
        fail("initial values require a separate initial-state relation");
      addRegister(r.getName().value_or(""), r.getData(), r.getClk(),
                  {r.getInput(), r.getReset(), r.getResetValue(), {}});
    } else if (auto r = dyn_cast<seq::CompRegClockEnabledOp>(op)) {
      if (r.getInitialValue())
        fail("initial values require a separate initial-state relation");
      addRegister(r.getName().value_or(""), r.getData(), r.getClk(),
                  {r.getInput(), r.getReset(), r.getResetValue(), r.getClockEnable()});
    } else if (!isa<hw::OutputOp>(op) &&
               (op.getNumResults() != 1 || op.getNumRegions() ||
                (!isa<hw::ConstantOp, hw::AggregateConstantOp, hw::BitcastOp,
                      hw::ArrayGetOp, hw::ArrayCreateOp, hw::ArrayConcatOp,
                      hw::ArrayInjectOp>(op) &&
                 op.getName().getDialectNamespace() != "comb"))) {
      fail("unsupported operation " + op.getName().getStringRef());
    }
  }

  // Keep single-bit logic as Bool internally. Every port and state element
  // remains a BitVec, including width-one arithmetic with wraparound.
  string read(Value v, bool asBit = false) {
    v = source(v);
    if ((opt.signature || opt.live) && !refs.contains(v))
      emit(v);
    used.insert(v);
    auto it = refs.find(v);
    if (it == refs.end())
      fail("unbound hardware value");
    auto &ref = it->second;
    if (asBit && width(v.getType()) != 1)
      fail("expected a one-bit operand");
    if (ref.boolean == asBit)
      return ref.text;
    return asBit ? "(BitVec.getLsbD " + ref.text + " 0)"
                 : "(BitVec.ofBool " + ref.text + ")";
  }

  // CIRCT represents ordered writes in a single process as a chain of
  // array updates. A later writer observes the result of each earlier
  // writer. Only extend the bounded-index rule to chains rooted in RAM.
  bool memoryArray(Value v) {
    for (unsigned depth = 0; depth < 1024; ++depth) {
      if (regs.contains(v)) return true;
      if (auto mux = v.getDefiningOp<comb::MuxOp>()) {
        auto update = mux.getTrueValue().getDefiningOp<hw::ArrayInjectOp>();
        if (!update || update.getInput() != mux.getFalseValue()) return false;
        v = mux.getFalseValue();
      } else if (auto update = v.getDefiningOp<hw::ArrayInjectOp>()) {
        v = update.getInput();
      } else return false;
    }
    return false;
  }

  // CIRCT packed arrays put index 0 in the least-significant bits.
  // Require total indexing. Compute larger offsets as bit vectors wide
  // enough for the maximum shift, never modulo the address width.
  unsigned checkedRows(Value store, Value index, unsigned bits) {
    unsigned w = width(index.getType());
    unsigned total = width(store.getType());
    if (w >= 31 || !bits || total % bits)
      fail("invalid memory width or address size");
    unsigned rows = total / bits;
    if (rows != (1u << w) && (!opt.signature || !memoryArray(store) ||
                              w != llvm::Log2_32_Ceil(rows)))
      fail("expected a power-of-two packed array with a full-width index");
    return rows;
  }

  string access(Value store, Value index, unsigned bits, string update = {}) {
    unsigned w = width(index.getType());
    unsigned total = width(store.getType());
    unsigned rows = checkedRows(store, index, bits);
    bool bounded = rows != (1u << w);
    if (opt.indexedArrays && isa<hw::ArrayType>(store.getType())) {
      auto data = read(store), addr = read(index);
      if (update.empty())
        return data + " " + addr;
      return "(fun (k : BitVec " + to_string(w) + ") => bif k == " + addr +
             " then " + update + " else " + data + " k)";
    }
    string word = to_string(bits);
    if (w <= 3 && !bounded) {
      string table;
      for (unsigned i = 0; i < (1u << w); ++i) {
        string elem = "BitVec.extractLsb' " + to_string(bits * i) + " " +
                      word + " " + read(store);
        string test = "(" + read(index) + " == BitVec.ofNat " +
                      to_string(w) + " " + to_string(i) + ")";
        if (!update.empty())
          table = "(bif " + test + " then " + update + " else " + elem +
                  ")" + (i ? " ++ " + table : "");
        else if (i == 0)
          table = elem;
        else
          table = "bif " + test + " then " + elem + " else (" + table + ")";
      }
      return table;
    }
    string size = to_string(total);
    // Reserve enough bits for the entire encoded address space, including
    // unused addresses. An offset must never wrap onto a different row.
    auto offsetBits = w + llvm::Log2_32_Ceil(bits);
    string offset = "((BitVec.setWidth " + to_string(offsetBits) +
                    " " + read(index) + ") * " + word + ")";
    // Two-state import maps an unmapped read to zero. Writes outside the
    // declared range leave the actual array unchanged. No padding state
    // or assumption on the externally supplied address is introduced.
    auto guard = [&](string expression) {
      if (!bounded) return expression;
      auto miss = !update.empty() ? read(store) : "(BitVec.ofNat " + word + " 0)";
      return "(bif BitVec.ult " + read(index) + " (BitVec.ofNat " +
             to_string(w) + " " + to_string(rows) + ") then (" +
             expression + ") else " + miss + ")";
    };
    if (update.empty())
      return guard("BitVec.extractLsb' 0 " + word + " (" + read(store) +
                   " >>> " + offset + ")");
    string mask = "((BitVec.setWidth " + size + " (BitVec.allOnes " + word +
                  ")) <<< " + offset + ")";
    return guard("(" + read(store) + " &&& ~~~" + mask + ") ||| ((BitVec.setWidth " +
                 size + " " + update + ") <<< " + offset + ")");
  }

  // An indexed state keeps each row symbolic. Do not silently coerce
  // operations that observe the entire packed representation.
  string leanType(Type type) {
    if (opt.indexedArrays)
      if (auto a = dyn_cast<hw::ArrayType>(type)) {
        auto rows = a.getNumElements();
        if (!isa<IntegerType>(a.getElementType()) || rows < 2 ||
            !llvm::isPowerOf2_64(rows))
          fail("indexed arrays require scalar rows and a power-of-two depth");
        return "(BitVec " + to_string(llvm::Log2_64(rows)) + " → BitVec " +
               to_string(width(a.getElementType())) + ")";
      }
    return "BitVec " + to_string(width(type));
  }

  // Both encodings use CIRCT's most-significant array element first.
  static APInt packConstant(hw::AggregateConstantOp rom) {
    auto type = rom->getResult(0).getType();
    auto array = dyn_cast<hw::ArrayType>(type);
    auto rows = rom.getFields();
    if (!array || !isa<IntegerType>(array.getElementType()) ||
        rows.size() != array.getNumElements())
      fail("expected a constant packed array of integers");
    auto size = width(array.getElementType());
    APInt value(width(type), 0);
    for (auto [i, row] : llvm::enumerate(llvm::reverse(rows))) {
      auto word = dyn_cast<IntegerAttr>(row);
      if (!word || word.getType() != array.getElementType())
        fail("constant array element type mismatch");
      value.insertBits(word.getValue(), i * size);
    }
    return value;
  }

  Term lower(Operation *op) {
    auto a = op->getOperands();
    Type type = op->getResult(0).getType();
    unsigned bits = width(type);
    if (opt.indexedArrays &&
        (isa<hw::ArrayType>(type) || llvm::any_of(op->getOperandTypes(),
            [](Type t) { return isa<hw::ArrayType>(t); })) &&
        !isa<hw::ArrayGetOp, hw::ArrayInjectOp, comb::MuxOp>(op))
      fail("unsupported indexed array observation");
    if (isa<hw::BitcastOp>(op)) {
      if (bits != width(a[0].getType()))
        fail("packed bitcast width mismatch");
      return {read(a[0])};
    }
    if (isa<hw::ArrayGetOp, seq::FirMemReadOp>(op))
      return {access(a[0], a[1], bits)};
    if (auto w = dyn_cast<hw::ArrayInjectOp>(op))
      return {access(w.getInput(), w.getIndex(), width(w.getElement().getType()),
                     read(w.getElement()))};
    if (auto rom = dyn_cast<hw::AggregateConstantOp>(op)) {
      // hw.aggregate_constant lists highest index first. Pack directly,
      // so large ROMs need no per-word Lean elaboration.
      auto hex = llvm::toString(packConstant(rom), 16, false);
      // Parsing very long numerals costs quadratic time in Lean. Preserve
      // every digit as data and leave the identical decoders folded when
      // the kernel checks definitional equality of two ROMs.
      string literal = hex.size() < 1024 ? "0x" + hex :
        "(\"" + hex + "\".toList.foldl (fun n c => n * 16 + (if c.toNat < 65 "
        "then c.toNat - 48 else c.toNat - 55)) 0)";
      return {"BitVec.ofNat " + to_string(bits) + " " + literal};
    }
    if (auto c = dyn_cast<hw::ConstantOp>(op)) {
      auto n = c.getValue();
      if (bits == 1)
        return {n.isZero() ? "false" : "true", true};
      return {"BitVec.ofNat " + to_string(bits) + " " + llvm::toString(n, 10, false)};
    }
    if (auto ex = dyn_cast<comb::ExtractOp>(op)) {
      auto lo = to_string(ex.getLowBit());
      if (bits == 1)
        return {"BitVec.getLsbD " + read(a[0]) + " " + lo, true};
      return {"BitVec.extractLsb' " + lo + " " + to_string(bits) + " " + read(a[0])};
    }
    if (isa<comb::ReplicateOp>(op))
      return {"BitVec.replicate " + to_string(bits / width(a[0].getType())) + " " +
              read(a[0])};
    if (auto cmp = dyn_cast<comb::ICmpOp>(op)) {
      auto pred = comb::stringifyICmpPredicate(cmp.getPredicate());
      auto l = read(a[0]), r = read(a[1]);
      if (pred == "eq" || pred == "ceq")
        return {l + " == " + r, true};
      if (pred == "ne" || pred == "cne")
        return {l + " != " + r, true};
      if (pred == "weq" || pred == "wne")
        fail("unsupported wildcard comparison");
      if (pred[1] == 'g')
        std::swap(l, r);
      return {"BitVec." + string(1, pred[0]) + "l" + pred[2] + " " + l + " " + r, true};
    }
    if (isa<comb::MuxOp>(op))
      return {"bif " + read(a[0], true) + " then " + read(a[1], bits == 1) +
                  " else " + read(a[2], bits == 1), bits == 1};
    if (isa<comb::ShrSOp>(op))
      return {"BitVec.sshiftRight' " + read(a[0]) + " " + read(a[1])};
    if (isa<comb::ParityOp>(op)) {
      // After stride s, each bit holds the xor of 2*s input bits starting
      // there. Logical shifts supply zero padding for non-power-of-two widths.
      string code = "(let parity := " + read(a[0]) + "; ";
      for (uint64_t stride = 1; stride < width(a[0].getType()); stride *= 2)
        code += "let parity := parity ^^^ (parity >>> (" + to_string(stride) +
                " : Nat)); ";
      return {code + "BitVec.getLsbD parity 0)", true};
    }

    bool scalar = bits == 1 && isa<comb::AndOp, comb::OrOp, comb::XorOp>(op);
    auto token = llvm::StringSwitch<const char *>(op->getName().getStringRef())
                     .Case("comb.and", scalar ? " && " : " &&& ")
                     .Case("comb.or", scalar ? " || " : " ||| ")
                     .Case("comb.xor", scalar ? " ^^ " : " ^^^ ")
                     .Case("comb.add", " + ")
                     .Case("comb.sub", " - ")
                     .Case("comb.mul", " * ")
                     .Case("comb.shl", " <<< ")
                     .Case("comb.shru", " >>> ")
                     // Both packed array operations put the high part first.
                     .Case("comb.concat", " ++ ").Case("hw.array_create", " ++ ")
                     .Case("hw.array_concat", " ++ ")
                     .Default(nullptr);
    if (!token || a.empty())
      fail("unsupported operation " + op->getName().getStringRef());
    string result;
    for (auto v : a) {
      if (!result.empty())
        result += token;
      result += read(v, scalar);
    }
    return {std::move(result), scalar};
  }

  // A graph region permits forward references. Registers form the only
  // legal cycle cuts. A second visit to a pending combinational value fails.
  void emit(Value v) {
    v = source(v);
    if (refs.contains(v))
      return;
    if (!pending.insert(v).second || pending.size() > 1024)
      fail("cyclic or excessively deep combinational graph");
    auto *op = v.getDefiningOp();
    if (!op)
      fail("unbound operand or data use of clock");
    Term result;
    if (auto fresh = otherRows.lookup(v)) {
      Value addr = op->getOperand(1);
      emit(addr);
      result.text = "bif " + read(addr) + " == " + read(row.index) +
                    " then " + read(row.data) + " else " + read(fresh);
    } else {
      if (projected.contains(op))
        fail("split RAM internal signal escaped projection");
      for (auto arg : op->getOperands())
        if (!isa<seq::FirMemReadOp>(op) || !isa<seq::ClockType>(arg.getType()))
          emit(arg);
      result = lower(op);
    }
    if (v.hasOneUse() && result.text.size() < 240)
      result.text = "(" + result.text + ")";
    else {
      string id = "v" + to_string(serial);
      body += "  let " + id + " := " + result.text + "\n";
      if (opt.stateLayout)
        letWidths.push_back(result.boolean ? 0u : width(v.getType()));
      result.text = id;
    }
    ++serial;
    refs.try_emplace(v, std::move(result));
    pending.erase(v);
  }

  string next(Value q) {
    if (auto it = splitMemories.find(q); it != splitMemories.end()) {
      const auto &mem = it->second;
      unsigned bits = width(cast<hw::ArrayType>(q.getType()).getElementType());
      auto old = "(" + access(q, mem.address, bits) + ")";
      string data;
      for (auto lane : llvm::reverse(mem.lanes)) {
        if (!data.empty()) data += " ++ ";
        data += "(bif " + read(lane.enable, true) + " then " + read(lane.data) +
                " else BitVec.extractLsb' " + to_string(lane.low) + " " +
                to_string(width(lane.data.getType())) + " " + old + ")";
      }
      return "(" + access(q, mem.address, bits, "(" + data + ")") + ")";
    }
    if (q == row.data) {
      string value;
      for (auto lane : row.lanes) {
        if (!value.empty())
          value = " ++ " + value;
        value = "(bif (" + read(row.address) + " == " + read(row.index) +
                ") && " + read(lane.enable, true) + " then " + read(lane.data) +
                " else BitVec.extractLsb' " + to_string(lane.low) + " " +
                to_string(width(lane.data.getType())) + " " + read(q) + ")" + value;
      }
      return "(" + value + ")";
    }
    if (isa<seq::FirMemType>(q.getType())) {
      auto wr = writes.lookup(q);
      if (!wr)
        return read(q);
      auto value = access(q, wr.getAddress(), width(wr.getData().getType()), read(wr.getData()));
      if (wr.getEnable())
        value = "bif " + read(wr.getEnable(), true) + " then (" + value +
                ") else " + read(q);
      return "(" + value + ")";
    }
    const auto r = regs.lookup(q);
    auto n = read(r.next);
    if (r.enable)
      n = "(bif " + read(r.enable, true) + " then " + n + " else " + read(q) + ")";
    if (r.reset)
      n = "(bif " + read(r.reset, true) + " then " + read(r.resetValue) +
          " else " + n + ")";
    return n;
  }

public:
  explicit Translation(const Options &opt) : opt(opt) {}

  string run(ModuleOp design) {
    for (auto &op : design.getBody()->getOperations()) {
      auto module = dyn_cast<hw::HWModuleOp>(op);
      if (!module || !modules.try_emplace(module.getSymName(), module).second)
        fail("expected closed HW modules");
    }
    auto module = modules.lookup(opt.top);
    if (!module)
      fail("unexpected top module");
    auto type = module.getModuleType();
    StringRef clockName;
    auto *block = module.getBodyBlock();
    auto end = dyn_cast<hw::OutputOp>(block->getTerminator());
    if (!end)
      fail("expected hw.output");
    for (auto p : type.getPorts())
      if (hw::hasHWInOutType(p.type))
        fail("bidirectional port");
    for (unsigned i = 0; i < type.getNumInputs(); ++i) {
      auto value = block->getArgument(i);
      if (isa<seq::ClockType>(value.getType())) {
        if (!opt.transition || clk)
          fail("expected at most one clock and --transition");
        clk = value;
        clockName = type.getInputName(i);
        continue;
      }
      inputs.push_back({type.getInputName(i), value});
    }
    for (unsigned i = 0; i < type.getNumOutputs(); ++i)
      outputs.push_back({type.getOutputName(i), end.getOperand(i)});
    expand(module);
    if (opt.watchRow && !row.data)
      fail("no split RAM to watch");
    if (outputs.empty() && state.empty())
      fail("module has no results");
    order(inputs, opt.inputs);
    order(outputs, opt.outputs);
    order(state, opt.state);
    string signature, streams;
    llvm::json::Object abi;
    if (opt.signature) {
      if (clk && clockName.empty())
        fail("unnamed clock");
      abi = llvm::json::Object{
          {"clock", clockName}, {"inputs", signaturePins(inputs)},
          {"outputs", signaturePins(outputs)}, {"state", signaturePins(state)}};
      if (opt.replay || opt.pairedReplay) {
        // One elaboration, clock check and hierarchy expansion. Each walk
        // starts with an empty numbering map. Keep the symbolic export on
        // this very same graph when a state layout was requested.
        if (opt.pairedReplay) {
          streams = replay(true);
          streams += replay(false);
        } else {
          streams = replay(opt.sourceSSA);
        }
        if (!opt.stateLayout) {
          llvm::raw_string_ostream(signature) << llvm::json::Value(std::move(abi)) << "\n";
          signature += streams;
          return signature;
        }
      }
    }

    string header = inputs.empty() && state.empty() ? " " : "";
    string result, values;
    auto bind = [&](ArrayRef<Port> ports, char prefix) {
      unsigned i = 0;
      for (auto p : ports) {
        auto id = string(1, prefix) + to_string(i++);

        refs.try_emplace(p.value, Term{id});
      }
    };
    bind(inputs, 'i');
    bind(state, 'q');
    auto checkGraph = [&] {
      for (auto *op : graph)
        for (auto v : op->getResults())
          emit(v);
    };
    // For a miter or a live traversal, start from every output and next value.
    // A child can expose pins that no parent consumes. Such logic must be
    // checked too, but should not introduce unused Lean let-bindings.
    if (!opt.signature && !opt.live)
      checkGraph();

    auto append = [&](Value v, const string &text) {
      if (!result.empty()) {
        result += " × ";
        values += ", ";
      }
      result += leanType(v.getType());
      values += text;
    };
    for (auto p : outputs)
      append(p.value, read(p.value));
    for (auto p : state)
      append(p.value, next(p.value));
    if (opt.memoryInputs) {
      llvm::json::Array pins;
      for (auto &pin : memoryInputs)
        pins.emplace_back(llvm::json::Array{pin.path, pin.module, pin.name,
                                           width(pin.wire.getType()), read(pin.wire)});
      abi["memory_inputs"] = std::move(pins);
    }
    for (auto ports : {ArrayRef<Port>(inputs), ArrayRef<Port>(state)})
      for (auto p : ports) {
        auto id = refs.lookup(p.value).text;
        if (!used.contains(p.value))
          id = "_" + id;
        header += "(" + id + " : " + leanType(p.value.getType()) + ") ";
      }
    if (opt.stateLayout) {
      abi["layout"] = layout.finish(state, used);
      abi["let_widths"] = std::move(letWidths);
    }
    if (opt.signature) {
      llvm::raw_string_ostream(signature) << llvm::json::Value(std::move(abi)) << "\n";
      signature += streams;
    }
    auto live = std::move(body);
    if (opt.signature || opt.live)
      checkGraph();
    return signature + "def " + opt.name.str() + " " + header + ": " + result + " :=\n" +
           live + "  (" + values + ")\n";
  }
};

#include "replay.h"

string translate(const Options &opt, std::unique_ptr<llvm::MemoryBuffer> buffer,
                 llvm::raw_ostream &diagnostics) {
  // The contract prefix travels separately from RTL so a large pin map
  // does not consume the operating system's command-line argument limit.
  StringRef contract;
  llvm::SourceMgr sources;
  bool projected = false, hasLoops = false;
  if (opt.moduleClosure)
    if (auto subset = moduleClosure(buffer->getBuffer(), opt, hasLoops)) {
      buffer = std::move(subset);
      projected = true;
    }
  if (opt.linkBytes) {
    if (opt.linkBytes >= buffer->getBufferSize())
      fail("truncated wiring input");
    // Keep the complete input alive for both views. The suffix still
    // ends at the original buffer's trailing NUL.
    contract = buffer->getBuffer().take_front(opt.linkBytes);
    auto rtl = buffer->getBuffer().drop_front(opt.linkBytes);
    sources.AddNewSourceBuffer(llvm::MemoryBuffer::getMemBuffer(rtl), llvm::SMLoc());
  } else
    sources.AddNewSourceBuffer(std::move(buffer), llvm::SMLoc());
  DialectRegistry registry;
  mlir::func::registerInlinerExtension(registry);
  MLIRContext ctx(registry, MLIRContext::Threading::DISABLED);
  ctx.loadDialect<hw::HWDialect, seq::SeqDialect, comb::CombDialect>();
  if (opt.mlir)
    ctx.loadDialect<llhd::LLHDDialect, verif::VerifDialect, cf::ControlFlowDialect>();
  SourceMgrDiagnosticHandler diag(sources, &ctx, diagnostics);
  OwningOpRef<ModuleOp> mod;
  if (opt.mlir) {
    if (!opt.parameters.empty())
      fail("parameters require SystemVerilog");
    mod = parseSourceFile<ModuleOp>(sources, &ctx);
    if (!mod)
      fail("cannot parse hardware MLIR");
  } else {
    DefaultTimingManager tm;
    tm.setEnabled(false);
    auto scope = tm.getRootScope();
    mod = ModuleOp::create(UnknownLoc::get(&ctx));
    ImportVerilogOptions opts;
    opts.mode = ImportVerilogOptions::Mode::OnlyImport;
    opts.singleUnit = true;
    opts.defines = {"SYNTHESIS"};
    opts.paramOverrides = opt.parameters;
    opts.topModules = {opt.entry(opt.top).str()};
    if (!opt.reference.empty())
      opts.topModules.push_back(opt.reference.str());
    for (const auto &v : opt.views)
      if (!v.top.empty() && !llvm::is_contained(opts.topModules, opt.entry(v.top).str()))
        opts.topModules.push_back(opt.entry(v.top).str());
    for (const auto &v : opt.transitions)
      if (!llvm::is_contained(opts.topModules, v.top.str()))
        opts.topModules.push_back(v.top.str());
    opts.allowUseBeforeDeclare = false;
    opts.ignoreUnknownModules = false;
    opts.librariesInheritMacros = false;
    if (failed(importVerilog(sources, &ctx, scope, *mod, &opts)))
      fail("cannot import SystemVerilog");
    if (!opt.reference.empty()) {
      if (failed(verify(*mod)))
        fail("cannot elaborate Moore hierarchy");
      return Topology().emit(*mod, opt.top, opt.reference, opt.name);
    }
    PassManager pm(&ctx);
    bool verifyEnds = opt.signature || projected || opt.select;
    if (verifyEnds) {
      // Re-verifying a complete imported tile after every intermediate
      // pass dominates large comparisons and cache projections. Check the
      // imported Moore and final HW graphs, then verify each copied slice.
      if (failed(verify(*mod))) fail("invalid Moore import");
      pm.enableVerifier(false);
    }
    // Only top-level views with no cut inputs can take the early
    // projection. Keep the full pipeline for unselected files and loops.
    bool loopFreeClosure = projected && !hasLoops;
    if (projected && opt.slice && opt.inputs && opt.inputs->empty() &&
        opt.outputs && opt.anchors.empty() &&
        llvm::all_of(opt.views, [](auto v) { return v.inputs.empty(); })) {
      PassManager pre(&ctx);
      pre.enableVerifier(false);
      populateVerilogToMoorePipeline(pre);
      if (failed(pre.run(*mod)) || failed(verify(*mod)))
        fail("invalid preprocessed Moore graph");
      if (auto subset = literalViews(*mod, opt))
        mod = std::move(subset);
      populateMooreToCorePipeline(pm);
    } else if (opt.slice && loopFreeClosure) {
      lowerSelectedMoore(pm);
    } else {
      populateVerilogToMoorePipeline(pm);
      populateMooreToCorePipeline(pm);
    }
    LlhdToCorePipelineOptions llhd;
    llhd.detectMemories = !opt.arrayRegisters;
    if (opt.slice)
      lowerSlices(pm, llhd.detectMemories, loopFreeClosure);
    else
      populateLlhdToCorePipeline(pm, llhd);
    if (failed(pm.run(*mod)))
      fail("cannot lower SystemVerilog");
    if (verifyEnds && failed(verify(*mod)))
      fail("invalid lowered hardware graph");
  }
  if (opt.slice) {
    // Keep the lowered parent immutable. Each slice owns a separate graph,
    // so a cut in one view cannot become an assumption in another.
    SliceIndex index;
    llvm::DenseMap<StringRef, string> unique;
    string result;
    auto emit = [&](const Options &view) {
      OwningOpRef<ModuleOp> dst = ModuleOp::create(mod->getLoc());
      HardwareSlice(*mod, view, *dst, index);
      auto body = Translation(view).run(*dst);
      auto [it, fresh] = unique.try_emplace(view.name, body);
      if (fresh)
        result += body;
      else if (it->second != body)
        fail("unequal hardware replicas for " + view.name);
    };
    emit(opt);
    auto view = opt;
    for (auto v : opt.views) {
      view.top = v.top.empty() ? opt.top : v.top;
      view.name = v.name;
      view.inputs = v.inputs;
      view.outputs = v.outputs;
      emit(view);
    }
    if (opt.linkBytes)
      result += PinMap(*mod, opt.top).emit(opt.links, contract);
    return result;
  }
  if (opt.observe)
    observeMemory(*mod, opt.top);
  if (opt.select)
    selectPorts(*mod, opt.top, *opt.select);
  // State, port order and the memory projection belong to one top only.
  // Reuse the immutable lowered design, never a previous translator's state.
  auto result = Translation(opt).run(*mod);
  for (auto v : opt.transitions) {
    auto peer = opt;
    peer.top = v.top;
    peer.name = v.name;
    peer.inputs = v.inputs;
    peer.outputs = v.outputs;
    peer.state = v.state;
    peer.watchRow = v.projection == "watch";
    peer.indexedArrays = v.projection == "indexed";
    result += Translation(peer).run(*mod);
  }
  return result;
}
} // namespace

// The extraction workers share the SDK image without spawning a process
// per cone. Each call owns a new context, Slang invocation and pass manager.
// ctypes copies the returned string before this thread issues another call.
static const char *translateWorker(int argc, const char *const *argv,
                                   StringRef text, bool terminated,
                                   int *failed) noexcept {
  static thread_local string result;
  result.clear();
  *failed = 1;
  try {
    Options opt(argc, argv);
    string diagnostics;
    llvm::raw_string_ostream stream(diagnostics);
    try {
      auto buffer = terminated
                        ? llvm::MemoryBuffer::getMemBuffer(text, "<circuit>")
                        : llvm::MemoryBuffer::getMemBufferCopy(text, "<circuit>");
      result = translate(opt, std::move(buffer), stream);
      *failed = 0;
    } catch (const std::exception &e) {
      result = diagnostics + e.what();
    }
  } catch (const std::exception &e) {
    result = e.what();
  }
  return result.c_str();
}

// The original ABI permits a byte span with no readable byte at text[len].
extern "C" __attribute__((visibility("default"))) const char *
fc_circt_lean(int argc, const char *const *argv, const char *text, size_t len,
              int *failed) noexcept {
  return translateWorker(argc, argv, StringRef(text, len), false, failed);
}

// Borrowed input. The caller keeps text[0..len] immutable until return,
// including a terminating NUL at text[len] (excluded from len).
extern "C" __attribute__((visibility("default"))) const char *
fc_circt_lean_z(int argc, const char *const *argv, const char *text, size_t len,
                int *failed) noexcept {
  return translateWorker(argc, argv, StringRef(text, len), true, failed);
}

int main(int argc, char **argv) {
  try {
    Options opt(argc, argv);
    auto buffer = llvm::MemoryBuffer::getFileOrSTDIN(opt.path);
    if (!buffer)
      fail(buffer.getError().message());
    llvm::outs() << translate(opt, std::move(*buffer), llvm::errs());
    return 0;
  } catch (const std::exception &e) {
    llvm::errs() << "circt-lean: " << e.what() << "\n";
    return 1;
  }
}
