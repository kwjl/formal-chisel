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
  auto zeroLiteral = [](E e) {
    return e->kind == Expr::Literal &&
           (e->text == "0" || (e->text.empty() && !e->params[0]));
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
    // driver. A literal zero stays zero across width conversions. Handle
    // resettable flops separately and keep explicitly preserved registers.
    std::erase_if(g->regs, [&](const Register &reg) {
      auto q = reg.target;
      if (reg.reset || !q->drive || g->taps.contains(q) ||
          !constant(q->drive) ||
          (q->drive->bits().width != q->bits().width &&
           !zeroLiteral(q->drive)) ||
          llvm::any_of(g->preserve, [&](auto &p) { return p.second == q; }))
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
  // siblings. Revisit a consumer when an unresolved upstream register
  // becomes a wire. Cycles do not wake themselves.
  using Candidate = std::pair<Graph *, const Register *>;
  llvm::DenseMap<E, SmallVector<Candidate, 1>> waiting;
  SmallVector<Candidate> ready;
  auto forward = [&](E q, E value) {
    q->kind = Expr::Wire;
    q->drive = value;
    if (auto it = waiting.find(q); it != waiting.end()) {
      ready.append(it->second);
      waiting.erase(it);
    }
  };
  auto resolve = [&](Graph *g, const Register &reg) {
    auto q = reg.target;
    int width = q->bits().width;
    if (q->kind != Expr::Reg || width <= 0 || !q->drive || g->taps.contains(q) ||
        llvm::any_of(g->preserve, [&](auto &p) { return p.second == q; }))
      return;
    unsigned holds = 0, localMuxes = 0;
    bool specialized = false;
    const bool directInput =
        q->drive->kind == Expr::Input && !drivers.count(q->drive);
    bool forwarded = directInput;
    E literal = nullptr;
    // Conservatively stop on large cones and cycles. Only a local
    // through-wire mux arm may witness exact, full-width self feedback.
    unsigned budget = 2048;
    // Disabled features commonly appear as (0 & a) & b. A known
    // zero factor suffices regardless of the other Boolean inputs.
    // For ordinary loads follow zeros across instance links and muxes.
    // For reset-only flops require a local, literal disabling factor.
    auto zeroFactor = [&](auto &&self, E e, unsigned depth) -> bool {
      if (!e || depth > 96 || !budget || e->bits().width != 1)
        return false;
      --budget;
      if (e->kind == Expr::Wire)
        return self(self, e->drive, depth + 1);
      if (e->kind == Expr::Literal)
        return zeroLiteral(e);
      if (!reg.reset) {
        if (e->kind == Expr::Invalid)
          return true;
        if (e->kind == Expr::Reg) {
          if (e != q)
            waiting[e].emplace_back(g, &reg);
          return false;
        }
        if (e->kind == Expr::Input) {
          if (auto pin = drivers.lookup(e))
            return self(self, pin, depth + 1);
          if (auto it = callers.find(e); it != callers.end())
            return llvm::all_of(it->second, [&](E pin) {
              return pin->drive && pin->drive->kind != Expr::Invalid &&
                     self(self, pin, depth + 1);
            });
        }
        if (e->kind == Expr::Mux)
          return self(self, e->args[1], depth + 1) &&
                 self(self, e->args[2], depth + 1);
        if (e->kind == Expr::Prim && e->text == "or" && e->args.size() == 2)
          return self(self, e->args[0], depth + 1) &&
                 self(self, e->args[1], depth + 1);
      }
      return e->kind == Expr::Prim && e->text == "and" &&
             e->args.size() == 2 &&
             (self(self, e->args[0], depth + 1) ||
              self(self, e->args[1], depth + 1));
    };
    // A synchronous reset takes effect at the edge. It cannot prevent
    // other registers sampling the old value at that same edge. If a
    // literal reset is the *only* possible write, choose it at power-up
    // as FIRRTL synthesis does and preserve it by induction. Only peel
    // exact local feedback and statically disabled write enables.
    if (reg.reset) {
      auto init = constant(reg.init);
      if (!init || init->bits().width != width)
        return;
      E data = q->drive;
      while (data != q) {
        if (!data || !budget || data->bits().width != width)
          return;
        --budget;
        if (data->kind == Expr::Wire)
          data = data->drive;
        else if (data->kind == Expr::Mux &&
                 zeroFactor(zeroFactor, data->args[0], 0))
          data = data->args[2];
        else
          return;
      }
      forward(q, reg.init);
      return;
    }
    // FIRRTL can retain indexed rows of a Boolean register bank even
    // when its non-indexed sibling folds. Keep OR-fed feedback under
    // address decoders, stateful enables and wide comparisons.
    auto scalar = [&](auto &&self, E e, unsigned depth) -> bool {
      if (!e || e->bits().width != 1 || depth > 96 || !budget)
        return false;
      --budget;
      if (e->kind == Expr::Wire)
        return self(self, e->drive, depth + 1);
      if (e->kind == Expr::Prim)
        return llvm::all_of(e->args, [&](E arg) {
          return self(self, arg, depth + 1);
        });
      return e->kind == Expr::Literal || e->kind == Expr::Input;
    };
    bool scalarEnable = true, onlyInvalid = true;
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
        onlyInvalid &= e->kind == Expr::Invalid;
        // LowerGraph::compute already resolves Invalid to a width-sized
        // zero. This also admits narrow zero arms of one-hot selects.
        if (e->kind == Expr::Invalid || zeroLiteral(e))
          e = g->zero;
        else if (e->bits().width != width &&
                 (!forwarded || e->bits().sign || e->bits().width <= 0 ||
                  e->bits().width > width))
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
            if (local && (pin->drive->kind != Expr::Input ||
                          drivers.count(pin->drive)))
              forwarded = false;
            specialized = true;
            return self(self, pin, false, depth + 1);
          });
        return false;
      case Expr::Mux:
        if (zeroFactor(zeroFactor, e->args[0], 0))
          return self(self, e->args[2], local, depth + 1);
        localMuxes += local;
        if (local && width == 1 && e->args[1]->kind == Expr::Prim &&
            e->args[1]->text == "or")
          scalarEnable &= scalar(scalar, e->args[0], 0);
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
    if (!visit(visit, q->drive, true, 0) || !literal)
      return;
    // Preserve direct interface samples unless every caller transparently
    // forwards a port. In that case the full driver walk has checked the
    // same literal for every wrapper, including unsigned zero extension.
    if (directInput && !forwarded)
      return;
    if (holds && !scalarEnable)
      return;
    // The reference can retain Boolean gates for nested feedback or a
    // direct local zero load. Only resolve a single hold-low mux if the
    // zero was derived through input bindings or Boolean simplification.
    // A bank with several write ports and only invalid loads has no
    // defined payload. Synthesis picks zero on every such load.
    bool unusedLane = holds == 1 && localMuxes > 1 && onlyInvalid && !specialized;
    if (width == 1 && holds && !unusedLane &&
        (holds != 1 || localMuxes != 1 || (literal == g->zero && !specialized)))
      return;
    auto local = g->make(Expr::Literal, literal->bits());
    local->text = literal->text;
    local->params[0] = literal->params[0];
    forward(q, local);
  };
  for (auto g : modules)
    for (auto &reg : g->regs)
      resolve(g, reg);
  while (!ready.empty()) {
    auto [g, reg] = ready.pop_back_val();
    resolve(g, *reg);
  }
  // A capability bit tied low by a sibling unit masks the consumer.
  // An equality check on a register can also be disabled by a wrapper.
  // Require agreement across all callers, and retain the actual data
  // registers. A masked slot may still hold nonconstant dispatch data.
  for (auto g : modules) {
    for (auto &op : g->pool) {
      if (op.kind != Expr::Prim || op.text != "and" || op.bits().width != 1 ||
          op.args.size() != 2 || g->taps.contains(&op))
        continue;
      for (unsigned i = 0; i < 2; ++i) {
        auto &arg = op.args[i];
        auto other = op.args[1 - i];
        if (arg->kind != Expr::Input || arg->bits().width != 1)
          continue;
        auto it = callers.find(arg);
        if (it != callers.end() && llvm::all_of(it->second, [&](E pin) {
              if (pin->drive && drivers.count(pin->drive)) {
                auto val = constant(pin);
                return val && zeroLiteral(val);
              }
              if (other->kind != Expr::Prim || other->text != "eq" ||
                  !llvm::any_of(other->args, [](E v) { return v->kind == Expr::Reg; }))
                return false;
              E input = pin;
              for (int n = 0; input && input->kind == Expr::Wire && n < 64; ++n)
                input = input->drive;
              if (!input || input->kind != Expr::Input)
                return false;
              auto upstream = callers.find(input);
              return upstream != callers.end() && llvm::all_of(upstream->second, [&](E source) {
                auto val = constant(source);
                return val && zeroLiteral(val);
              });
            }))
          arg = g->zero;
      }
    }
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
      if (e->hasArgs())
        todo.append(e->args.begin(), e->args.end());
      else if (!e->aggregate())
        push(e->drive);
    }
  }
  return seen;
}

} // namespace direct::boom
