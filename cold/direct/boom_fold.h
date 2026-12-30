// Closed-hierarchy simplifications before constructing HW/Comb/Seq.
#pragma once
#include "boom_graph.h"

namespace direct::boom {

// Only forward exact, statically driven literals. A child module can
// have many callers. Never infer a value from one caller's inputs.
// Preserve the interface, including clocks and every observation cut.
inline void propagateOutputs(ArrayRef<Graph *> modules) {
  llvm::DenseMap<E, E> drivers;
  for (auto g : modules)
    for (auto &inst : g->instances) {
      SmallVector<E> pins;
      leaves(inst.module->ports, [&](E e) { pins.push_back(e); });
      unsigned i = 0;
      leaves(inst.ports, [&](E e) {
        auto pin = pins[i++];
        if (e->kind == Expr::Input && !inst.module->parameters)
          drivers[e] = pin;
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
      if (reg.reset || !q->drive || q->drive->bits().width != q->bits().width ||
          !constant(q->drive) || llvm::any_of(g->preserve,
              [&](auto &p) { return p.second == q; }))
        return false;
      q->kind = Expr::Wire;
      return true;
    });
  }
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
