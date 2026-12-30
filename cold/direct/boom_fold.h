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
  // Keep single-bit hold-or-zero and nested Boolean feedback. The
  // reference can retain feedback gates on these paths. A simple
  // hold-or-one resolves high across module boundaries.
  for (auto g : modules)
    std::erase_if(g->regs, [&](const Register &reg) {
      auto q = reg.target;
      int width = q->bits().width;
      if (reg.reset || width <= 0 || !q->drive || g->taps.contains(q) ||
          llvm::any_of(g->preserve, [&](auto &p) { return p.second == q; }))
        return false;
      unsigned holds = 0;
      E literal = nullptr;
      // Conservatively stop on large cones and cycles. Only a local
      // through-wire mux arm may witness exact, full-width self feedback.
      unsigned budget = 2048;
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
              return self(self, pin, false, depth + 1);
            });
          return false;
        case Expr::Mux:
          return self(self, e->args[1], local, depth + 1) &&
                 self(self, e->args[2], local, depth + 1);
        case Expr::Prim:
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
        return false;
      if (width == 1 &&
          (holds != 1 || !(literal->text == "1" ||
                           (literal->text.empty() && literal->params[0] == 1))))
        return false;
      auto local = g->make(Expr::Literal, literal->bits());
      local->text = literal->text;
      local->params[0] = literal->params[0];
      q->kind = Expr::Wire;
      q->drive = local;
      return true;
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
