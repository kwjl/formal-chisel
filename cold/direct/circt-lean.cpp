// Translate a verified CIRCT hardware graph directly to a Lean BitVec function.
// The only identifiers supplied to Lean are the checked declaration name and
// positional binders. Neither RTL syntax nor printed MLIR is parsed as text.
#include "circt/Conversion/ImportVerilog.h"
#include "circt/Dialect/Comb/CombOps.h"
#include "circt/Dialect/HW/HWOps.h"
#include "circt/Dialect/Seq/SeqOps.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSwitch.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/SourceMgr.h"
#include "mlir/Dialect/Func/Extensions/InlinerExtension.h"
#include "mlir/IR/Diagnostics.h"
#include "mlir/Parser/Parser.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Support/Timing.h"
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

unsigned width(Type type) {
  auto t = dyn_cast<IntegerType>(type);
  if (!t || !t.isSignless() || !t.getWidth())
    fail("expected a nonempty signless integer");
  return t.getWidth();
}

struct Options {
  bool mlir = false;
  bool transition = false;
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
      else if (key == "--transition")
        transition = true;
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
      fail("usage: circt-lean [--mlir] [--transition] [--inputs a:8,b:8] "
           "[--outputs y:8] [--state q:8] Top leanName [file]");
    if (name.empty() || !llvm::isAlpha(name.front()) ||
        !llvm::all_of(name, [](char ch) { return llvm::isAlnum(ch) || ch == '_'; }))
      fail("invalid Lean declaration name");
  }
};

struct Port {
  StringRef name;
  Value value;
};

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
  llvm::DenseMap<Value, Term> refs;
  llvm::DenseSet<Value> pending;
  llvm::DenseMap<Value, Register> regs;
  SmallVector<Port> inputs, outputs, state;
  Value clk;
  string body;
  size_t serial = 0;

  void addRegister(StringRef name, Value q, Value clock, Register reg) {
    if (!opt.transition || !clk || clk != clock)
      fail("state requires --transition and one direct positive-edge clock");
    if (bool(reg.reset) != bool(reg.resetValue))
      fail("incomplete register reset");
    state.push_back({name, q});
    regs[q] = reg;
  }

  void collect(Operation &op) {
    if (auto r = dyn_cast<seq::FirRegOp>(op)) {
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
                (!isa<hw::ConstantOp, hw::BitcastOp, hw::ArrayGetOp>(op) &&
                 op.getName().getDialectNamespace() != "comb"))) {
      fail("unsupported operation " + op.getName().getStringRef());
    }
  }

  // Keep single-bit logic as Bool internally. Every port and state element
  // remains a BitVec, including width-one arithmetic with wraparound.
  string read(Value v, bool asBit = false) {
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

  Term lower(Operation *op) {
    auto a = op->getOperands();
    Type type = op->getResult(0).getType();
    // Packed vectors use CIRCT's index-zero-at-the-LSB convention. Restrict
    // dynamic indices to a complete domain. No out-of-bounds default can
    // silently turn an undefined value into a concrete one.
    if (isa<hw::BitcastOp>(op)) {
      for (auto t : {type, a[0].getType()}) {
        if (auto array = dyn_cast<hw::ArrayType>(t))
          t = array.getElementType();
        width(t);
      }
      return {read(a[0])};
    }
    unsigned bits = width(type);
    if (isa<hw::ArrayGetOp>(op)) {
      auto array = cast<hw::ArrayType>(a[0].getType());
      unsigned w = width(a[1].getType());
      if (w > 6 || array.getNumElements() != (1u << w))
        fail("expected a power-of-two packed array with at most 64 elements");
      string table;
      for (unsigned i = 0; i < array.getNumElements(); ++i) {
        string elem = "BitVec.extractLsb' " + to_string(bits * i) + " " +
                      to_string(bits) + " " + read(a[0]);
        if (i == 0)
          table = elem;
        else
          table = "bif (" + read(a[1]) + " == BitVec.ofNat " +
                  to_string(w) + " " + to_string(i) + ") then " + elem +
                  " else (" + table + ")";
      }
      return {table};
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
                     .Case("comb.concat", " ++ ")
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
    if (refs.contains(v))
      return;
    if (!pending.insert(v).second || pending.size() > 1024)
      fail("cyclic or excessively deep combinational graph");
    auto *op = v.getDefiningOp();
    if (!op)
      fail("unbound operand or data use of clock");
    for (auto arg : op->getOperands())
      emit(arg);
    Term result = lower(op);
    if (v.hasOneUse() && result.text.size() < 240)
      result.text = "(" + result.text + ")";
    else {
      string id = "v" + to_string(serial);
      body += "  let " + id + " := " + result.text + "\n";
      result.text = id;
    }
    ++serial;
    refs.try_emplace(v, std::move(result));
    pending.erase(v);
  }

  string next(Value q) {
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

  string run(hw::HWModuleOp module) {
    auto type = module.getModuleType();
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
        continue;
      }
      inputs.push_back({type.getInputName(i), value});
    }
    for (unsigned i = 0; i < type.getNumOutputs(); ++i)
      outputs.push_back({type.getOutputName(i), end.getOperand(i)});
    for (auto &op : *block)
      collect(op);
    if (outputs.empty() && state.empty())
      fail("module has no results");
    order(inputs, opt.inputs);
    order(outputs, opt.outputs);
    order(state, opt.state);

    string header = inputs.empty() && state.empty() ? " " : "";
    string result, values;
    auto bind = [&](ArrayRef<Port> ports, char prefix) {
      unsigned i = 0;
      for (auto p : ports) {
        auto id = string(1, prefix) + to_string(i++);
        auto w = width(p.value.getType());
        header += "(" + id + " : BitVec " + to_string(w) + ") ";
        refs.try_emplace(p.value, Term{id});
      }
    };
    bind(inputs, 'i');
    bind(state, 'q');
    for (auto &op : *block)
      for (auto v : op.getResults())
        emit(v);

    auto append = [&](Value v, const string &text) {
      if (!result.empty()) {
        result += " × ";
        values += ", ";
      }
      result += "BitVec " + to_string(width(v.getType()));
      values += text;
    };
    for (auto p : outputs)
      append(p.value, read(p.value));
    for (auto p : state)
      append(p.value, next(p.value));
    return "def " + opt.name.str() + " " + header + ": " + result + " :=\n" +
           body + "  (" + values + ")\n";
  }
};

string translate(const Options &opt, std::unique_ptr<llvm::MemoryBuffer> buffer,
                 llvm::raw_ostream &diagnostics) {
  llvm::SourceMgr sources;
  sources.AddNewSourceBuffer(std::move(buffer), llvm::SMLoc());
  DialectRegistry registry;
  mlir::func::registerInlinerExtension(registry);
  MLIRContext ctx(registry, MLIRContext::Threading::DISABLED);
  ctx.loadDialect<hw::HWDialect, seq::SeqDialect, comb::CombDialect>();
  SourceMgrDiagnosticHandler diag(sources, &ctx, diagnostics);
  OwningOpRef<ModuleOp> mod;
  if (opt.mlir) {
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
    opts.topModules = {opt.top.str()};
    opts.allowUseBeforeDeclare = false;
    opts.ignoreUnknownModules = false;
    opts.librariesInheritMacros = false;
    if (failed(importVerilog(sources, &ctx, scope, *mod, &opts)))
      fail("cannot import SystemVerilog");
    PassManager pm(&ctx);
    populateVerilogToMoorePipeline(pm);
    populateMooreToCorePipeline(pm);
    populateLlhdToCorePipeline(pm, {});
    if (failed(pm.run(*mod)))
      fail("cannot lower SystemVerilog");
  }
  if (!llvm::hasSingleElement(mod->getBody()->getOperations()))
    fail("expected one closed HW module");
  auto top = dyn_cast<hw::HWModuleOp>(mod->getBody()->front());
  if (!top || top.getSymName() != opt.top)
    fail("unexpected top module");
  return Translation(opt).run(top);
}
} // namespace

// The extraction workers share the SDK image without spawning a process
// per cone. Each call owns a new context, Slang invocation and pass manager.
// ctypes copies the returned string before this thread issues another call.
extern "C" __attribute__((visibility("default"))) const char *
fc_circt_lean(int argc, const char *const *argv, const char *text, size_t len,
              int *failed) noexcept {
  static thread_local string result;
  result.clear();
  *failed = 1;
  try {
    Options opt(argc, argv);
    string diagnostics;
    llvm::raw_string_ostream stream(diagnostics);
    try {
      result = translate(opt, llvm::MemoryBuffer::getMemBufferCopy(
                                  StringRef(text, len), "<circuit>"), stream);
      *failed = 0;
    } catch (const std::exception &e) {
      result = diagnostics + e.what();
    }
  } catch (const std::exception &e) {
    result = e.what();
  }
  return result.c_str();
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
