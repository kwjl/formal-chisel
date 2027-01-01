// Synthesis of a hierarchical Chisel stream directly into HW/Comb/Seq.
#pragma once
#include "boom_fold.h"
#include "boom_ram.h"
#include "circt/Support/BackedgeBuilder.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include <exception>

namespace direct::boom {

struct LowerGraph {
  Graph &g;
  ModuleBuilder b;
  BackedgeBuilder back;
  struct Deferred {
    Backedge ref;
    E source;
    int width;
  };
  std::vector<Deferred> pending;
  llvm::DenseMap<E, Value> edges, clocks;

  Value constant(int width, int n = 0) {
    return b.constant(APInt(width, n));
  }
  Value defer(E e, int width) {
    if (!width)
      return {};
    if (!e)
      return constant(width);
    if (width == e->bits().width)
      if (auto v = edges.lookup(e))
        return v;
    auto ref = back.get(b.getIntegerType(native::checked(width)));
    pending.push_back({ref, e, width});
    if (width == e->bits().width)
      edges[e] = ref;
    return ref;
  }
  Value clock(E e) {
    if (auto result = clocks.lookup(e))
      return result;
    if (e->bits().width != 1)
      unsupported("non-bit clock");
    return clocks[e] = seq::ToClockOp::create(b, defer(e, 1));
  }
  Value fit(E e, int width) { return resize(b, {get(e), e->bits()}, width); }
  Value compute(E e, int width) {
    switch (e->kind) {
    case Expr::Wire:
      if (!e->drive)
        unsupported(g.id + ": undriven wire");
      return fit(e->drive, width);
    case Expr::Literal: {
      if (e->text.empty())
        return constant(width, e->params[0]);
      auto v = decimal(e->text);
      if (!(e->type.sign ? v.isSignedIntN(width) : v.isIntN(width)))
        fail(g.id + ": integer overflow");
      return b.constant(e->type.sign ? v.sextOrTrunc(width)
                                      : v.zextOrTrunc(width));
    }
    case Expr::Invalid:
      return constant(width);
    case Expr::Prim: {
      // Fold (x & y) & x, including through an observed intermediate
      // wire. Preserve every extension/truncation boundary. Without this
      // step the outer term bypasses the cut that already includes x.
      if (e->text == "and" && width == 1 && e->args.size() == 2) {
        for (unsigned i = 0; i < 2; ++i) {
          E arg = e->args[i], other = e->args[1 - i];
          auto nested = arg;
          for (unsigned n = 0; n < 8 && nested && nested->bits().width == 1 &&
                               nested->kind == Expr::Wire; ++n)
            nested = nested->drive;
          if (nested && nested->kind == Expr::Prim && nested->text == "and" &&
              arg->bits().width == 1 && nested->bits().width == 1 &&
              other->bits().width == 1 && llvm::is_contained(nested->args, other))
            return get(arg);
        }
      }
      SmallVector<Arg, 3> a;
      for (auto x : e->args)
        a.push_back({get(x), x->bits()});
      return emit(b, e->text, a, ArrayRef<int>(e->params, e->nparams),
                  e->bits(), e->decoder);
    }
    case Expr::Mux: {
      auto sel = get(e->args[0]);
      if (!sel || !sel.getType().isInteger(1))
        unsupported("non-boolean mux");
      auto l = fit(e->args[1], width), r = fit(e->args[2], width);
      if (l == r)
        return l;
      return comb::MuxOp::create(b, sel, l, r, false);
    }
    case Expr::Index: {
      unsigned n = e->args.size() - 1;
      if (n == 1)
        return get(e->args[1]);
      unsigned bits = llvm::Log2_32_Ceil(n);
      auto index = fit(e->args[0], bits);
      SmallVector<Value> rows;
      for (unsigned i = 1; i <= n; ++i)
        rows.push_back(fit(e->args[i], width));
      rows.resize(1u << bits, rows.front());
      std::reverse(rows.begin(), rows.end());
      return hw::ArrayGetOp::create(b, hw::ArrayCreateOp::create(b, rows),
                                    index);
    }
    default:
      unsupported(g.id + ": missing signal source");
    }
  }
  Value get(E e) {
    if (e->result)
      return e->result;
    int width = e->bits().width;
    if (!width)
      return {};
    if (width < 0)
      unsupported(g.id + ": unresolved width");
    if (e->busy)
      unsupported(g.id + ": combinational cycle");
    e->busy = true;
    e->result = compute(e, width);
    if (!g.taps.empty()) {
      auto tap = g.taps.find(e);
      if (tap != g.taps.end()) {
        auto name = b.getStringAttr(tap->second);
        e->result = hw::WireOp::create(b, e->result, name, hw::InnerSymAttr::get(name));
      }
    }
    e->busy = false;
    return e->result;
  }

  // FIRRTL lays out element zero at the low end of a packed memory word.
  template <class F> static void ramLeaves(E e, F &&f) {
    if (!e->aggregate())
      return f(e);
    if (e->kind == Expr::Vec) {
      for (auto &a : llvm::reverse(e->fields))
        ramLeaves(a.value, f);
    } else {
      for (auto &a : e->fields)
        ramLeaves(a.value, f);
    }
  }

  void ram(Memory &ram, const llvm::DenseSet<E> &needed) {
    std::vector<int> widths;
    ramLeaves(ram.element, [&](E e) { widths.push_back(e->bits().width); });
    std::vector<bool> live(widths.size());
    for (auto &a : ram.accesses) {
      unsigned i = 0;
      ramLeaves(a.port, [&](E e) {
        if (needed.contains(e))
          live[i] = true;
        ++i;
      });
    }
    for (unsigned i = 0; i < live.size(); ++i)
      if (!live[i])
        widths[i] = 0;
    std::vector<RamPort> ports;
    for (auto &a : ram.accesses) {
      bool write = false;
      ramLeaves(a.port, [&](E e) { write |= e->mask != nullptr; });
      if ((a.direction == 1 && write) || a.direction > 2)
        unsupported("inconsistent memory port");
      write |= a.direction == 2;
      auto &p = ports.emplace_back();
      p.read = !write;
      p.write = write;
      p.addr = defer(a.index, a.index->bits().width);
      p.enable = defer(a.enable, 1);
      p.clock = clock(a.clock);
      if (write)
        ramLeaves(a.port, [&](E e) {
          // A when nested immediately inside this write already includes the
          // mport guard. Seq gates all lanes with that same enable, so retain
          // only the individual lane test on the mask pin.
          auto bit = e->mask;
          if (bit && bit->kind == Expr::Prim && bit->text == "and" &&
              bit->args.size() == 2 && bit->args[0] == a.enable)
            bit = bit->args[1];
          int width = widths[p.data.size()];
          p.mask.push_back(defer(bit, width ? 1 : 0));
          p.data.push_back(defer(e->drive, width));
        });
    }
    // Only merge ports when the two enables contain complementary terms
    // of the same one-bit signal. Stop at registers, casts and disjunctions.
    bool exclusive = false;
    E writeMode = nullptr;
    if (ram.sync && ports.size() == 2 && ports[0].read != ports[1].read &&
        ports[0].clock == ports[1].clock) {
      llvm::DenseSet<E> positive[2];
      SmallVector<E> negative[2];
      for (unsigned i = 0; i < 2; ++i) {
        SmallVector<E> todo{ram.accesses[i].enable};
        while (!todo.empty()) {
          auto e = todo.pop_back_val();
          if (e->bits().width != 1 || !positive[i].insert(e).second)
            continue;
          if (e->kind == Expr::Wire && e->drive)
            todo.push_back(e->drive);
          if (e->kind != Expr::Prim)
            continue;
          if (e->text == "and")
            todo.append(e->args.begin(), e->args.end());
          else if (e->text == "not" ||
                   (e->text == "eq" && e->args[1]->kind == Expr::Literal &&
                    e->args[1]->text == "0"))
            negative[i].push_back(e->args[0]);
        }
      }
      for (unsigned i = 0; i < 2; ++i)
        for (auto e : negative[i])
          if (positive[1-i].contains(e)) {
            exclusive = true;
            // The common complement is the port direction, even during
            // idle cycles. The full enable still selects the address and
            // qualifies every access. Break ties by expression traversal order.
            if (ports[i].read && !writeMode)
              writeMode = e;
          }
    }
    auto data = memory(b, ram.name, ram.depth, ram.sync, ram.ruw, widths, ports,
                       exclusive, writeMode ? defer(writeMode, 1) : Value{});
    for (unsigned i = 0; i < ports.size(); ++i) {
      if (!ports[i].read)
        continue;
      unsigned j = 0;
      ramLeaves(ram.accesses[i].port, [&](E e) { e->result = data[i][j++]; });
    }
  }

  LowerGraph(Graph &graph, Location loc, bool simulation)
      : g(graph), b(loc, loc.getContext()), back(b, loc) {
    auto block = cast<hw::HWModuleOp>(g.module).getBodyBlock();
    b.setInsertionPointToStart(block);
    unsigned in = 0;
    leaves(g.ports, [&](E e) {
      if (e->kind == Expr::Input && e->bits().width)
        e->result = block->getArgument(in++);
    });
    for (auto &instance : g.instances) {
      SmallVector<Value> inputs;
      leaves(instance.ports, [&](E e) {
        if (e->kind == Expr::Wire && e->bits().width)
          inputs.push_back(defer(e, e->bits().width));
      });
      auto op =
          hw::InstanceOp::create(b, instance.module->module, instance.name,
                                 inputs, instance.module->parameters);
      unsigned out = 0;
      leaves(instance.ports, [&](E e) {
        if (e->kind == Expr::Input && e->bits().width)
          e->result = op.getResult(out++);
        if (e->kind == Expr::Input && e->drive && e->bits().width)
          e->result = fit(e->drive, e->bits().width);
      });
    }
    for (auto &reg : g.regs) {
      auto q = reg.target;
      int width = q->bits().width;
      if (!width)
        continue;
      auto init = constant(native::checked(width));
      auto clk = clock(reg.clk);
      auto name = b.getStringAttr(reg.name);
      // The Icarus test profile uses Seq's register op with CIRCT's
      // RANDOMIZE_REG_INIT support. Both variants use the same D/clock/reset.
      if (simulation) {
        if (reg.reset)
          q->result = seq::FirRegOp::create(
              b, init, clk, name, defer(reg.reset, 1), defer(reg.init, width));
        else
          q->result = seq::FirRegOp::create(b, init, clk, name);
      } else if (reg.reset)
        q->result = seq::CompRegOp::create(b, init, clk, defer(reg.reset, 1),
                                           defer(reg.init, width), name);
      else
        q->result = seq::CompRegOp::create(b, init, clk, name);
    }
    if (!g.memories.empty()) {
      auto needed = usedSignals(g);
      for (auto &[name, mem] : g.memories)
        ram(mem, needed);
    }
    for (auto &reg : g.regs) {
      auto q = reg.target;
      if (q->result)
        q->result.getDefiningOp()->setOperand(0,
                                              fit(q->drive, q->bits().width));
    }
    for (auto &edge : pending)
      edge.ref.setValue(fit(edge.source, edge.width));
    for (auto &[name, e] : g.preserve) {
      auto attr = b.getStringAttr(name);
      if (e->kind == Expr::Reg)
        get(e).getDefiningOp()->setAttr("inner_sym",
                                        hw::InnerSymAttr::get(attr));
      else
        hw::WireOp::create(b, get(e), attr, hw::InnerSymAttr::get(attr));
    }
    SmallVector<Value> outputs;
    leaves(g.ports, [&](E e) {
      if (e->kind == Expr::Wire && e->bits().width)
        outputs.push_back(get(e));
    });
    // Synthesis drops assertion-only fanout. Preserve the original
    // predicate when a proof observes it (e.g. replay permission).
    SmallVector<std::pair<StringRef, E>> extra;
    for (auto &[e, name] : g.taps)
      if (!e->result)
        extra.emplace_back(name, e);
    llvm::sort(extra);
    for (auto [name, e] : extra)
      get(e);
    block->back().setOperands(outputs);
  }
};

struct Report {
  std::string inlineVerilog;
  unsigned prints = 0, assertions = 0, inliningHints = 0, shared = 0;
  void publish() const {
    if (inlineVerilog.empty())
      return;
    std::error_code ec;
    llvm::raw_fd_ostream source("plusarg_reader.v", ec);
    if (ec)
      fail(ec.message());
    source << inlineVerilog;
    source.close();
    llvm::raw_fd_ostream files("filelist.f", ec, llvm::sys::fs::OF_Append);
    if (ec || source.has_error())
      fail("writing inline Verilog");
    files << "plusarg_reader.v\n";
    files.close();
    if (files.has_error())
      fail("writing file list");
  }
};

inline void annotations(Graphs &lib, const llvm::json::Array &list,
                        StringRef top, Report &report) {
  for (auto &a : list) {
    auto obj = a.getAsObject();
    if (!obj)
      fail("invalid annotation");
    auto kind = obj->getString("class").value_or("");
    auto target = obj->getString("target").value_or("");
    if (kind == "firrtl.transforms.BlackBoxInlineAnno" &&
        target == (top + ".plusarg_reader").str() &&
        obj->getString("name") == "plusarg_reader.v" &&
        report.inlineVerilog.empty()) {
      report.inlineVerilog = obj->getString("text").value_or("").str();
      if (report.inlineVerilog.empty())
        fail("empty black box");
    } else if (kind == "firrtl.passes.InlineAnnotation") {
      auto [owner, name] = target.split('.');
      if (owner != top || !lib.count(name))
        unsupported("invalid inline request");
      ++report.inliningHints; // Structural optimization hint, retain hierarchy.
    } else if (kind == "firrtl.transforms.DontTouchAnnotation") {
      auto [owner, path] = target.split('|');
      auto [mod, ref] = path.split('>');
      if (owner != ("~" + top).str() || !lib.count(mod))
        unsupported("nonlocal DontTouch");
      auto &graph = lib.at(mod);
      auto [name, index] = ref.split('[');
      auto e = graph.lookup(name);
      auto flat = name.str();
      if (!index.empty()) {
        unsigned i;
        if (!index.consume_back("]") || index.getAsInteger(10, i) ||
            !e->aggregate() || i >= e->fields.size())
          unsupported("invalid DontTouch index");
        e = e->fields[i].value;
        flat += "_" + std::to_string(i);
      }
      paths(e, flat, [&](E v, const std::string &s) {
        graph.preserve.emplace_back(s, v);
      });
    } else
      unsupported("unsupported annotation " + kind);
  }
}

// Stable observation names refer only to existing scalar graph nodes.
// A path starts at a flattened Chisel name and can follow a wire driver
// (d) or a numbered operand. No expressions or drivers are supplied by
// the contract. Insert each identity on the actual fanout before export.
inline void observe(Graphs &lib, StringRef file) {
  auto buf = llvm::MemoryBuffer::getFile(file);
  if (!buf)
    fail(buf.getError().message());
  auto json = llvm::json::parse((*buf)->getBuffer());
  if (!json)
    fail(llvm::toString(json.takeError()));
  if (!json->getAsObject())
    fail("expected graph observation map");
  for (auto &[mod, taps] : *json->getAsObject()) {
    if (!lib.count(mod) || !taps.getAsObject())
      unsupported("unknown observation module " + mod.str());
    Graph &g = lib.at(mod);
    llvm::StringMap<E> symbols;
    for (auto &[name, e] : g.vars)
      paths(e, name.str(), [&](E leaf, const std::string &key) {
        auto [it, ok] = symbols.try_emplace(key, leaf);
        if (!ok && it->second != leaf)
          it->second = nullptr;
      });
    for (auto &[name, path] : *taps.getAsObject()) {
      auto text = path.getAsString().value_or("");
      auto [base, rest] = text.split('/');
      E e = symbols.lookup(base);
      while (e && !rest.empty()) {
        auto [step, tail] = rest.split('/');
        rest = tail;
        unsigned n;
        if (step == "d" && e->kind == Expr::Wire)
          e = e->drive;
        else if (e->hasArgs() && !step.getAsInteger(10, n) && n < e->args.size())
          e = e->args[n];
        else
          unsupported("invalid observation operand " + text);
      }
      if (!e || e->aggregate() || e->bits().width <= 0 ||
          e->kind == Expr::Input || e->kind == Expr::Reg ||
          e->kind == Expr::Port || !StringRef(name).starts_with("fc_") ||
          symbols.count(name) || !g.taps.try_emplace(e, name.str()).second)
        unsupported(g.id + ": missing, ambiguous or duplicate tap " + text);
    }
  }
}

inline mlir::ModuleOp construct(MLIRContext &ctx, StringRef data,
                                StringRef &top, Report &report,
                                bool simulation, StringRef observations = {}) {
  Reader r{data};
  if (r.take(4) != "FCB1")
    fail("expected FCB1");
  top = r.str();
  auto meta = llvm::json::parse(r.str());
  if (!meta)
    fail(llvm::toString(meta.takeError()));
  auto *list = meta->getAsArray();
  if (!list)
    fail("invalid annotation list");
  SmallVector<StringRef> targets;
  for (auto &a : *list) {
    auto obj = a.getAsObject();
    if (!obj)
      fail("invalid annotation");
    targets.push_back(obj->getString("target").value_or(""));
  }
  Graphs lib;
  llvm::DenseMap<StringRef, Graph *> definitions;
  llvm::DenseMap<Graph *, Graph *> aliases;
  llvm::DenseMap<Graph *, StringRef> signatures;
  std::vector<Graph *> order;
  OpBuilder b(&ctx);
  OwningOpRef<mlir::ModuleOp> root(mlir::ModuleOp::create(b.getUnknownLoc()));
  for (auto n = r.count(); n; --n) {
    auto k = r.tag();
    auto name = r.str();
    if (lib.count(name))
      fail("duplicate module");
    auto &g = lib[name];
    auto start = r.bytes;
    g.interface(name, r);
    if (k == 1) {
      auto ports = start.drop_back(r.bytes.size());
      g.bytes = r.str();
      // Full encoded port signature and body equality, including child
      // references and memories. Leave inferred ports independent, since
      // different parents may force different widths. Keep every annotation
      // target distinct even if its body has an unannotated twin.
      if (name != top &&
          llvm::none_of(g.pool, [](const Expr &e) { return e.widthVar; }) &&
          llvm::none_of(targets,
                        [&](StringRef t) { return t.contains(name); })) {
        auto key = start.drop_back(r.bytes.size());
        auto [it, fresh] = definitions.try_emplace(key, &g);
        if (!fresh) {
          aliases[&g] = it->second;
          continue;
        }
        signatures[&g] = ports;
      }
    } else {
      if (k != 2 || name != "plusarg_reader" || r.str() != name)
        unsupported("external module " + name);
      g.bytes = {};
      SmallVector<Attribute> params;
      for (auto j = r.count(); j; --j) {
        auto key = r.str();
        auto kind = r.tag();
        auto val = r.str();
        if (kind == 1) {
          auto v = decimal(val);
          if (!v.isSignedIntN(32))
            unsupported("external parameter width");
          auto attr = b.getIntegerAttr(b.getI32Type(), v.sextOrTrunc(32));
          params.push_back(hw::ParamDeclAttr::get(key, attr));
        } else if (kind == 2)
          params.push_back(hw::ParamDeclAttr::get(&ctx, b.getStringAttr(key),
                                                  b.getNoneType(),
                                                  b.getStringAttr(val)));
        else
          unsupported("external parameter");
      }
      g.parameters = b.getArrayAttr(params);
    }
    order.push_back(&g);
  }
  if (!r.bytes.empty() || !lib.count(top))
    fail("missing top or trailing bytes");

  // Parsing a body only writes its own graph. Instance creation clones the
  // child's immutable port shape, never its drivers. Cross-module width
  // variables are read-only until solve() below. Keep the original body
  // spans for ordered structural sharing after parse consumes each cursor.
  struct ParseJob {
    Graph *graph;
    StringRef body;
    std::exception_ptr error;
  };
  std::vector<ParseJob> jobs;
  jobs.reserve(order.size());
  for (auto *g : order)
    jobs.push_back({g, g->bytes, {}});
  SmallVector<ParseJob *> schedule;
  for (auto &job : jobs)
    schedule.push_back(&job);
  llvm::stable_sort(schedule, [](auto *a, auto *b) {
    return a->body.size() > b->body.size();
  });
  mlir::parallelForEach(&ctx, schedule, [&](ParseJob *job) {
    try {
      job->graph->parse(lib);
    } catch (...) {
      job->error = std::current_exception();
    }
  });

  // Parents can differ solely by instance numbering in child module symbols.
  // Compare all intervening byte ranges and the exact canonical child at
  // each parsed reference. No textual renaming or hash-only comparison.
  using Pattern = SmallVector<std::pair<StringRef, Graph *>, 4>;
  llvm::DenseMap<StringRef, std::vector<std::pair<Pattern, Graph *>>> shapes;
  auto canonical = [&](Graph *g) {
    while (auto next = aliases.lookup(g))
      g = next;
    return g;
  };
  size_t keep = 0;
  for (auto &[g, encoded, error] : jobs) {
    if (error)
      std::rethrow_exception(error);
    auto body = encoded;
    auto ports = signatures.lookup(g);
    if (!ports.empty() && !g->instances.empty()) {
      Pattern key;
      for (const auto &inst : g->instances) {
        key.emplace_back(body.take_front(inst.reference.begin() - body.begin()),
                         canonical(inst.module));
        body = body.drop_front(inst.reference.end() - body.begin());
      }
      key.emplace_back(body, nullptr);
      auto &variants = shapes[ports];
      auto found = llvm::find_if(variants,
                                 [&](const auto &v) { return v.first == key; });
      if (found != variants.end()) {
        aliases[g] = found->second;
        continue;
      }
      variants.emplace_back(std::move(key), g);
    }
    order[keep++] = g;
  }
  order.resize(keep);
  // Ports are cloned on each occurrence. Only the module definition
  // changes here, keeping distinct instances and their state intact.
  for (auto g : order)
    for (auto &inst : g->instances)
      inst.module = canonical(inst.module);
  report.shared = aliases.size();
  for (auto &[id, g] : lib) {
    auto def = canonical(&g);
    report.assertions += def->assertions;
    report.prints += def->prints;
  }
  annotations(lib, *list, top, report);
  for (auto [alias, def] : aliases)
    lib.erase(alias->id);
  if (report.inlineVerilog.empty() == bool(lib.count("plusarg_reader")))
    unsupported("missing black box binding");
  for (unsigned iteration = 0;; ++iteration) {
    bool changed = false;
    for (auto g : order)
      changed |= g->solve();
    if (!changed)
      break;
    if (iteration > 512)
      unsupported("width inference did not converge");
  }
  if (!observations.empty())
    observe(lib, observations);
  // Resolve any references to child widths before releasing individual
  // module graphs. Cross-module propagation copies constants locally.
  for (auto *g : order)
    g->freezeWidths();
  if (!simulation)
    propagateOutputs(order, top);
  b.setInsertionPointToEnd(root->getBody());
  for (auto g : order) {
    SmallVector<hw::PortInfo> ports;
    unsigned in = 0, out = 0;
    llvm::StringSet<> names;
    paths(g->ports, "", [&](E e, const std::string &name) {
      int w = e->bits().width;
      if (!w)
        return;
      if (!names.insert(name).second)
        unsupported("flattened pin name collision");
      bool output = e->kind != Expr::Input;
      ports.push_back(
          {{b.getStringAttr(name), b.getIntegerType(native::checked(w)),
            output ? hw::ModulePort::Output : hw::ModulePort::Input},
           output ? out++ : in++,
           {},
           root->getLoc()});
    });
    auto name = b.getStringAttr(g->id);
    if (g->parameters) {
      // Instance arguments are not defaults. A parameter with an equal
      // default is omitted by ExportVerilog, changing black box behavior.
      SmallVector<Attribute> declarations;
      for (auto param : g->parameters.getAsRange<hw::ParamDeclAttr>())
        declarations.push_back(
            hw::ParamDeclAttr::get(param.getName(), param.getType()));
      g->module = hw::HWModuleExternOp::create(
          b, root->getLoc(), name, ArrayRef<hw::PortInfo>(ports), g->id,
          b.getArrayAttr(declarations));
    } else
      g->module = hw::HWModuleOp::create(b, root->getLoc(), name,
                                         ArrayRef<hw::PortInfo>(ports));
  }
  // Module signatures and width variables are immutable here. Keep symbol
  // creation and export in declaration order while lowering disjoint bodies.
  llvm::stable_sort(
      order, [](auto a, auto b) { return a->pool.size() > b->pool.size(); });
  std::vector<std::string> errors(order.size());
  mlir::parallelForEach(&ctx, llvm::seq<size_t>(0, order.size()),
                        [&](size_t i) {
                          auto g = order[i];
                          if (g->parameters)
                            return;
                          try {
                            LowerGraph lower(*g, root->getLoc(), simulation);
                          } catch (const native::Unsupported &e) {
                            errors[i] = (g->id + ": " + e.why).str();
                          }
                          // Other workers only need the signature installed
                          // above. Reclaim each graph as its body reaches HW.
                          g->pool.clear();
                          g->arena.Reset();
                        });
  for (auto &e : errors)
    if (!e.empty())
      unsupported(e);
  if (failed(mlir::verify(*root)))
    fail("invalid native HW graph");
  return root.release();
}
} // namespace direct::boom
