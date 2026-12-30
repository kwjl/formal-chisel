// Closed-hierarchy simplifications before constructing HW/Comb/Seq.
#pragma once
#include "boom_graph.h"

namespace direct::boom {

// Only forward exact, statically driven literals. A child module can
// have many callers. Never infer a value from one caller's inputs.
// Preserve the interface, including clocks and every observation cut.
inline void propagateOutputs(ArrayRef<Graph *> modules, StringRef top) {
  llvm::DenseMap<E, E> drivers;
  llvm::DenseMap<E, SmallVector<E, 1>> callers;
  for (auto g : modules)
    for (auto &inst : g->instances) {
      SmallVector<E> pins;
      leaves(inst.module->ports, [&](E e) { pins.push_back(e); });
      unsigned i = 0;
      leaves(inst.ports, [&](E e) {
        auto pin = pins[i++];
        if (e->kind == Expr::Input && !inst.module->parameters)
          drivers[e] = pin;
        // Even if a spare wrapper instantiates the declared top, its
        // external inputs remain free. Black boxes stay opaque both ways.
        if (e->kind == Expr::Wire && !inst.module->parameters &&
            inst.module->id != top)
          callers[pin].push_back(e);
      });
    }
  auto constant = [&](E e) -> E {
    int width = e->bits().width;
    for (unsigned n = 0; e && n < 64 && e->bits().width == width; ++n) {
      if (e->kind == Expr::Literal)
        return e;
      if (e->kind == Expr::Wire)
        e = e->drive;
      else if (e->kind == Expr::Input)
        e = drivers.lookup(e);
      else
        break;
    }
    return nullptr;
  };
  for (auto g : modules) {
    for (auto &inst : g->instances)
      leaves(inst.ports, [&](E e) {
        if (e->kind == Expr::Input)
          if (auto value = constant(e)) {
            auto local = g->make(Expr::Literal, value->bits());
            local->text = value->text;
            local->params[0] = value->params[0];
            e->drive = local;
          }
      });
    // FIRRTL constant propagation chooses the constant for the undefined
    // first value of an uninitialized flop with an unconditional constant
    // driver. Do not touch resettable or explicitly preserved registers.
    std::erase_if(g->regs, [&](const Register &reg) {
      auto q = reg.target;
      if (reg.reset || !q->drive || g->taps.contains(q) ||
          q->drive->bits().width != q->bits().width ||
          !constant(q->drive) || llvm::any_of(g->preserve,
              [&](auto &p) { return p.second == q; }))
        return false;
      q->kind = Expr::Wire;
      return true;
    });
  }
  // A synthesis-only choice for an unconstrained initial value. If the
  // next value is always either that very same register or a single literal
  // C, choosing C at power-up makes its whole trace constant by induction.
  // Discover constants through all callers, without specializing the module
  // interface or assuming independent instance registers are equal.
  // Definitions are ordered by instantiation, not data flow between
  // siblings. Revisit a Boolean consumer when its first unresolved
  // upstream register becomes a wire. Cycles do not wake themselves.
  using Candidate = std::pair<Graph *, const Register *>;
  llvm::DenseMap<E, SmallVector<Candidate, 1>> waiting;
  SmallVector<Candidate> ready;
  auto resolve = [&](Graph *g, const Register &reg) {
    auto q = reg.target;
    int width = q->bits().width;
    if (reg.reset || width <= 0 || !q->drive || g->taps.contains(q) ||
        llvm::any_of(g->preserve, [&](auto &p) { return p.second == q; }))
      return;
    unsigned holds = 0, localMuxes = 0;
    bool specialized = false;
    E literal = nullptr;
    // Conservatively stop on large cones and cycles. Only a local
    // through-wire mux arm may witness exact, full-width self feedback.
    unsigned budget = 2048;
    // Disabled features commonly appear as (0 & a) & b. A known
    // zero factor suffices regardless of the other Boolean inputs.
    auto zeroFactor = [&](auto &&self, E e, unsigned depth) -> bool {
      if (!e || depth > 96 || !budget || e->bits().width != 1)
        return false;
      --budget;
      if (e->kind == Expr::Wire)
        return self(self, e->drive, depth + 1);
      if (e->kind == Expr::Literal)
        return e->text == "0" || (e->text.empty() && !e->params[0]);
      return e->kind == Expr::Prim && e->text == "and" &&
             e->args.size() == 2 &&
             (self(self, e->args[0], depth + 1) ||
              self(self, e->args[1], depth + 1));
    };
    auto visit = [&](auto &&self, E e, bool local, unsigned depth) -> bool {
      if (!e || depth > 96 || !budget)
        return false;
      --budget;
      if (e == q) {
        if (!local)
          return false;
        ++holds;
        return true;
      }
      if (e->kind == Expr::Invalid || e->kind == Expr::Literal) {
        // LowerGraph::compute already resolves Invalid to a width-sized
        // zero. This also admits narrow zero arms of one-hot selects.
        if (e->kind == Expr::Invalid || e->text == "0" ||
            (e->text.empty() && !e->params[0]))
          e = g->zero;
        else if (e->bits().width != width)
          return false;
        if (!literal)
          literal = e;
        return literal->bits().sign == e->bits().sign &&
               literal->text == e->text && literal->params[0] == e->params[0];
      }
      if (e->bits().width != width)
        return false;
      switch (e->kind) {
      case Expr::Reg:
        if (width == 1 && !local && specialized)
          waiting[e].emplace_back(g, &reg);
        return false;
      case Expr::Wire:
        return self(self, e->drive, local, depth + 1);
      case Expr::Input:
        if (auto pin = drivers.lookup(e))
          return self(self, pin, false, depth + 1);
        if (auto it = callers.find(e); it != callers.end())
          return llvm::all_of(it->second, [&](E pin) {
            // An explicitly disconnected input is not a literal binding.
            // Keep this module's behavior when used on its own (for
            // example, a multiplier's optional transaction tag). A
            // locally computed output still uses normal Invalid lowering.
            if (local && (!pin->drive || pin->drive->kind == Expr::Invalid))
              return false;
            specialized = true;
            return self(self, pin, false, depth + 1);
          });
        return false;
      case Expr::Mux:
        localMuxes += local;
        return self(self, e->args[1], local, depth + 1) &&
               self(self, e->args[2], local, depth + 1);
      case Expr::Prim:
        if (width == 1 && zeroFactor(zeroFactor, e, depth)) {
          specialized = true;
          return self(self, g->zero, false, depth + 1);
        }
        // Idempotent reductions of matching constants only.
        return e->args.size() == 2 && (e->text == "or" || e->text == "and") &&
               llvm::all_of(e->args, [&](E arg) {
                 return self(self, arg, false, depth + 1);
               });
      default:
        return false;
      }
    };
    if (!visit(visit, q->drive, true, 0) || !holds || !literal)
      return;
    // The reference can retain Boolean gates for nested feedback or a
    // direct local zero load. Only resolve a single hold-low mux if the
    // zero was derived through an input binding or an absorbing AND.
    if (width == 1 && (holds != 1 || localMuxes != 1 ||
                       (literal == g->zero && !specialized)))
      return;
    auto local = g->make(Expr::Literal, literal->bits());
    local->text = literal->text;
    local->params[0] = literal->params[0];
    q->kind = Expr::Wire;
    q->drive = local;
    if (auto it = waiting.find(q); it != waiting.end()) {
      ready.append(it->second);
      waiting.erase(it);
    }
  };
  for (auto g : modules)
    for (auto &reg : g->regs)
      resolve(g, reg);
  while (!ready.empty()) {
    auto [g, reg] = ready.pop_back_val();
    resolve(g, *reg);
  }
  for (auto g : modules)
    std::erase_if(g->regs, [](const Register &reg) {
      return reg.target->kind == Expr::Wire;
    });
}

// A row lane whose every read is dead cannot affect the design. Start
// at every externally consumed signal, including feedback, memory controls,
// writes and verification taps. Keep the union across all read ports.
inline llvm::DenseSet<E> usedSignals(Graph &g) {
  SmallVector<E> todo;
  auto push = [&](E e) { if (e) todo.push_back(e); };
  leaves(g.ports, push);
  for (auto &inst : g.instances)
    leaves(inst.ports, push);
  for (auto &reg : g.regs) {
    push(reg.target);
    push(reg.reset);
    push(reg.init);
    push(reg.clk);
  }
  for (auto &[name, ram] : g.memories)
    for (auto &a : ram.accesses) {
      push(a.index);
      push(a.clock);
      push(a.enable);
      leaves(a.port, [&](E e) { push(e->mask); push(e->drive); });
    }
  for (auto &[name, e] : g.preserve)
    push(e);
  for (auto &[e, name] : g.taps)
    push(e);
  llvm::DenseSet<E> seen;
  while (!todo.empty()) {
    auto e = todo.pop_back_val();
    if (seen.insert(e).second) {
      push(e->drive);
      todo.append(e->args);
    }
  }
  return seen;
}

} // namespace direct::boom
