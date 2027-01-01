// The hierarchical FCB1 path resolves types and last connects before creating
// SSA. This is important for wires read before their final drive, child ports
// with inferred widths and register feedback across conditional statements.
#pragma once
#include "boom_ops.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/Support/Allocator.h"
#include <deque>
#include <memory>
#include <type_traits>

namespace direct::boom {
using namespace circt;
using namespace mlir;
using native::unsupported;

struct Expr;
using E = Expr *;
struct Field {
  StringRef name;
  E value;
  bool flip = false;
};

struct Expr {
  enum Kind : uint8_t {
    Wire,
    Input,
    Reg,
    Port,
    Literal,
    Prim,
    Mux,
    Index,
    Bundle,
    Vec,
    Invalid
  };
  Bits type;
  unsigned nparams = 0;
  Kind kind;
  bool busy = false;
  bool decoder = false;
  E widthVar = nullptr; // Shared by every occurrence of a vector or port type.
  Value result;
  StringRef text;

  // The kind determines which parts of a node are live. Folding a Reg
  // to a Wire retains its driver, the only kind change after creation.
  union {
    E drive;
    llvm::MutableArrayRef<E> args;
    llvm::MutableArrayRef<Field> fields;
  };
  union {
    E mask; // Only memory ports have write masks.
    int params[2]{};
  };

  Expr(Kind k, Bits t) : type(t), kind(k) {
    if (aggregate())
      std::construct_at(&fields);
    else if (hasArgs())
      std::construct_at(&args);
    else
      drive = nullptr;
    if (kind == Port)
      mask = nullptr;
  }
  bool aggregate() const { return kind == Bundle || kind == Vec; }
  bool hasArgs() const { return kind == Prim || kind == Mux || kind == Index; }
  Bits bits() const { return widthVar ? widthVar->type : type; }
};

template <class F> void leaves(E e, F &&f) {
  if (!e->aggregate())
    return f(e);
  for (auto &a : e->fields)
    leaves(a.value, f);
}

template <class F> void paths(E e, std::string path, F &&f) {
  if (!e->aggregate())
    return f(e, path);
  unsigned i = 0;
  for (auto &a : e->fields) {
    auto suffix = e->kind == Expr::Vec ? std::to_string(i++) : a.name.str();
    paths(a.value, path.empty() ? suffix : path + "_" + suffix, f);
  }
}

struct Graph;
using Graphs = std::map<StringRef, Graph>;
struct Register {
  E target, clk, reset, init;
  std::string name;
};
struct Instance {
  StringRef name;
  Graph *module;
  E ports;
  StringRef reference; // Encoded module symbol, including its FCB1 length.
};
struct Access {
  E port, index, clock, enable;
  unsigned direction;
};
struct Memory {
  StringRef name;
  E element;
  int depth;
  bool sync;
  int ruw;
  std::vector<Access> accesses;
};

struct Graph : ShapeReader {
  StringRef id;

  // The arity of every node is known on entry. Keep operands and fields
  // in exact-size slices of this graph's arena instead of reserving inline
  // operands and a vector on every signal. Only the elements change later.
  llvm::BumpPtrAllocator arena;
  std::deque<Expr> pool;

  E ports;
  Operation *module = nullptr;
  ArrayAttr parameters;
  std::vector<Register> regs;
  std::vector<Instance> instances;
  std::map<StringRef, Memory> memories;
  llvm::DenseMap<StringRef, E> vars;
  llvm::DenseMap<E, E> declaredUnder;
  // With an invalid default, ExpandWhens uses the first valid drive
  // for the entire arm. Later drives in this arm must depend only on
  // their local guards, even when two sibling whens have no else.
  struct DriveScope {
    E guard;
    llvm::SmallMapVector<E, E, 4> first;
  };
  DriveScope *arm = nullptr;
  std::vector<std::pair<E, E>> widths;
  std::vector<E> pending;
  std::vector<std::pair<std::string, E>> preserve;
  llvm::DenseMap<E, std::string> taps;
  E one, zero;
  unsigned assertions = 0, prints = 0;

  template <typename T> llvm::MutableArrayRef<T> allocate(size_t n) {
    static_assert(std::is_trivially_destructible_v<T>);
    if (!n)
      return {};
    auto *data = arena.Allocate<T>(n);
    std::uninitialized_default_construct_n(data, n);
    return {data, n};
  }

  E make(Expr::Kind kind, Bits t = {-1, false}) {
    return &pool.emplace_back(kind, t);
  }

  // Clone a type with independent signals but the same width variables.
  E clone(E type, Expr::Kind kind, bool inverse = false, bool pin = false) {
    if (!type->aggregate()) {
      if (pin)
        kind = type->kind;
      if (inverse)
        kind = type->kind == Expr::Input ? Expr::Wire : Expr::Input;
      auto e = make(kind, type->type);
      e->widthVar = type->widthVar;
      return e;
    }
    auto e = make(type->kind);
    e->fields = type->fields.copy(arena);
    for (auto &field : e->fields)
      field.value = clone(field.value, kind, inverse, pin);
    return e;
  }

  E shape(Expr::Kind kind, bool pin = false, int depth = 0) {
    if (depth > 128)
      fail("deep aggregate");
    auto t = tag();
    if (t == 6) {
      auto e = make(Expr::Bundle);
      e->fields = allocate<Field>(count());
      for (auto &field : e->fields) {
        auto name = str();
        bool flip = tag();
        auto flow = pin && flip
                        ? (kind == Expr::Input ? Expr::Wire : Expr::Input)
                        : kind;
        field = {name, shape(flow, pin, depth + 1), flip};
      }
      return e;
    }
    if (t == 7) {
      int n = number();
      if (n < 0 || n > 65536)
        unsupported("invalid vector length");
      auto e = make(Expr::Vec);
      auto item = shape(kind, pin, depth + 1);
      e->fields = allocate<Field>(n);
      for (int i = 0; i < n; ++i)
        e->fields[i] = {{}, i ? clone(item, kind, false, pin) : item};
      return e;
    }
    if (t == 9)
      return shape(kind, pin, depth + 1);
    if (t == 4 && kind == Expr::Reg)
      unsupported("abstract reset register");
    if (t < 1 || t > 4)
      unsupported("asynchronous reset or analog signal");
    int width = t < 3 ? number() : 1;
    if (width < -1 || width > 65536)
      unsupported("invalid signal width");
    auto e = make(kind, {width, t == 2});
    if (width < 0)
      e->widthVar = e;
    return e;
  }

  void interface(StringRef name, Reader &src) {
    id = name;
    bytes = src.bytes;
    ports = make(Expr::Bundle);
    ports->fields = allocate<Field>(count());
    for (auto &field : ports->fields) {
      auto key = str();
      bool output = tag();
      auto e = shape(output ? Expr::Wire : Expr::Input, true);
      field = {key, e, !output};
      vars[key] = e;
    }
    src.bytes = bytes;
  }

  E lookup(StringRef name) {
    if (auto e = vars.lookup(name))
      return e;
    fail(id + ": unknown signal " + name);
  }

  E literal(int width, StringRef value, bool sign = false) {
    if (width == -1) {
      auto v = decimal(value);
      width = sign ? v.getSignificantBits() : std::max(1u, v.getActiveBits());
    }
    if (width < 0 || width > 65536)
      unsupported("invalid literal width");
    auto e = make(Expr::Literal, {width, sign});
    e->text = value;
    return e;
  }

  Bits evalType(E e) {
    if (e->kind == Expr::Mux) {
      auto l = e->args[1]->bits(), r = e->args[2]->bits();
      return {std::max(l.width, r.width), l.sign || r.sign};
    }
    SmallVector<Bits, 3> a;
    for (E x : e->args)
      a.push_back(x->bits());
    return infer(e->text, a, ArrayRef<int>(e->params, e->nparams));
  }
  E typed(E e) {
    e->type = evalType(e);
    if (e->type.width < 0 ||
        llvm::any_of(
            e->args, [](E a) { return a->widthVar || a->bits().width < 0; })) {
      e->widthVar = e;
      pending.push_back(e);
    }
    return e;
  }
  E prim(StringRef op, ArrayRef<E> a) {
    auto e = make(Expr::Prim);
    e->text = op;
    e->args = a.copy(arena);
    return typed(e);
  }
  E conjunction(E a, E b) {
    if (!a || a == one)
      return b;
    if (!b || b == one)
      return a;
    return prim("and", {a, b});
  }

  // Aggregate muxes and subaccesses project onto individual leaves. Keep
  // the selector attached to each lvalue so a dynamic write can be decoded.
  E select(Expr::Kind k, E cond, ArrayRef<E> values) {
    if (values.empty())
      unsupported("selection from empty vector");
    auto t = values.front();
    if (t->aggregate()) {
      auto e = make(t->kind);
      e->fields = allocate<Field>(t->fields.size());
      for (size_t i = 0; i < t->fields.size(); ++i) {
        auto &a = t->fields[i];
        SmallVector<E> lanes;
        for (auto v : values) {
          if (v->kind != t->kind || v->fields.size() != t->fields.size() ||
              v->fields[i].name != a.name || v->fields[i].flip != a.flip)
            fail("incompatible vector shapes");
          lanes.push_back(v->fields[i].value);
        }
        e->fields[i] = {a.name, select(k, cond, lanes), a.flip};
      }
      return e;
    }
    auto e = make(k, t->type);
    e->args = allocate<E>(1 + values.size());
    e->args[0] = cond;
    llvm::copy(values, e->args.begin() + 1);
    if (k == Expr::Mux)
      return typed(e);
    e->widthVar = t->widthVar;
    return e;
  }

  E expr(unsigned depth = 0) {
    if (depth > 512)
      fail("deep expression");
    auto k = tag();
    if (k == 1)
      return lookup(str());
    if (k >= 2 && k <= 4) {
      auto base = expr(depth + 1);
      if (!base->aggregate())
        fail(id + ": expected aggregate");
      if (k == 2) {
        auto name = str();
        for (auto &a : base->fields)
          if (a.name == name)
            return a.value;
        fail(id + ": missing field " + name);
      }
      if (k == 3) {
        unsigned i = number();
        if (i >= base->fields.size())
          fail(id + ": invalid static index");
        return base->fields[i].value;
      }
      auto index = expr(depth + 1);
      SmallVector<E> lanes;
      for (auto &a : base->fields)
        lanes.push_back(a.value);
      return select(Expr::Index, index, lanes);
    }
    if (k == 5 || k == 6) {
      int w = number();
      return literal(w, str(), k == 6);
    }
    if (k == 7) {
      auto c = expr(depth + 1), l = expr(depth + 1), r = expr(depth + 1);
      return select(Expr::Mux, c, {l, r});
    }
    if (k != 8)
      fail("invalid expression");
    auto e = make(Expr::Prim);
    e->text = str();
    e->args = allocate<E>(count());
    for (auto &arg : e->args)
      arg = expr(depth + 1);
    e->nparams = count();
    if (e->nparams > 2)
      unsupported("primitive arity");
    for (unsigned i = 0; i < e->nparams; ++i)
      e->params[i] = number();
    if (e->text == "mux" && e->args.size() == 3)
      return select(Expr::Mux, e->args[0], {e->args[1], e->args[2]});
    return typed(e);
  }

  void constrain(E sink, E source) {
    if (sink->widthVar)
      widths.emplace_back(sink->widthVar, source);
  }

  // ExpandWhens only guards writes crossing a scope boundary. In
  // when(c) { val q = RegNext(d); y := q }, q samples d on every
  // edge. A nested when(d) driving q is conditional on d alone.
  E localEnable(E enable, E enclosing) {
    if (enable == enclosing)
      return nullptr;
    if (!enable || enable->kind != Expr::Prim || enable->text != "and")
      fail(id + ": drive outside declaration scope");
    auto parent = localEnable(enable->args[0], enclosing);
    return conjunction(parent, enable->args[1]);
  }

  void connect(E dest, E src, E enable) {
    if (src && dest->aggregate() != src->aggregate())
      fail(id + ": incompatible connect");
    if (dest->aggregate()) {
      if (src && src->fields.size() != dest->fields.size())
        fail(id + ": aggregate shape mismatch");
      unsigned i = 0;
      for (auto &a : dest->fields) {
        if (src && (src->kind != dest->kind || src->fields[i].name != a.name ||
                    src->fields[i].flip != a.flip))
          fail(id + ": incompatible aggregate fields");
        auto b = src ? src->fields[i++].value : nullptr;
        if (src && a.flip)
          connect(b, a.value, enable);
        else
          connect(a.value, b, enable);
      }
      return;
    }
    if (dest->kind == Expr::Index) {
      int n = dest->args.size() - 1;
      if (n == 1)
        return connect(dest->args[1], src, enable);
      unsigned bits = llvm::Log2_32_Ceil(n);
      auto index = dest->args[0];
      if (index->widthVar) {
        // A width variable may grow after crossing a module boundary.
        // Pad before taking the low address bits, even for narrow indices.
        auto pad = make(Expr::Prim);
        pad->text = "pad";
        pad->args = ArrayRef<E>{index}.copy(arena);
        pad->params[0] = bits;
        pad->nparams = 1;
        index = typed(pad);
      }
      if (index->widthVar || index->bits().width > int(bits)) {
        auto cut = make(Expr::Prim);
        cut->text = "bits";
        cut->args = ArrayRef<E>{index}.copy(arena);
        cut->params[0] = bits - 1;
        cut->nparams = 2;
        index = typed(cut);
      }
      for (int i = 0; i < n; ++i) {
        auto eq = make(Expr::Literal, {int(bits), false});
        eq->params[0] = i;
        auto hit = prim("eq", {index, eq});
        auto c = conjunction(enable, hit);
        hit->decoder = c->decoder = true;
        connect(dest->args[i + 1], src, c);
      }
      return;
    }
    if (dest->kind == Expr::Reg || dest->kind == Expr::Wire)
      if (auto scope = declaredUnder.lookup(dest))
        enable = localEnable(enable, scope);
    if (dest->kind == Expr::Input && !src)
      return;
    if (dest->kind != Expr::Wire && dest->kind != Expr::Reg &&
        dest->kind != Expr::Port)
      fail(id + ": invalid destination");
    if (!src) {
      src = make(Expr::Invalid, dest->type);
      src->widthVar = dest->widthVar;
    } else {
      constrain(dest, src);
      if (dest->kind == Expr::Port)
        dest->mask = !enable       ? one
                     : !dest->mask ? enable
                                   : prim("or", {dest->mask, enable});
    }
    if (arm && dest->kind == Expr::Wire && src->kind != Expr::Invalid &&
        (!dest->drive || dest->drive->kind == Expr::Invalid)) {
      arm->first.insert({dest, nullptr});
      declaredUnder[dest] = arm->guard;
    }
    if (enable && dest->drive && dest->drive->kind != Expr::Invalid) {
      // Coercion is to the sink type on both branches, before selection.
      auto mux = make(Expr::Mux, dest->type);
      mux->widthVar = dest->widthVar;
      mux->args = ArrayRef<E>{enable, src, dest->drive}.copy(arena);
      src = mux;
    }
    dest->drive = src;
  }

  void addRegister(E target, E clk, E reset, E init, std::string name) {
    if (init &&
        (target->aggregate() != init->aggregate() ||
         (target->aggregate() && target->fields.size() != init->fields.size())))
      fail(id + ": incompatible reset type");
    if (!target->aggregate()) {
      regs.push_back({target, clk, reset, init, name});
      target->drive = target;
      if (init)
        constrain(target, init);
      return;
    }
    for (size_t i = 0; i < target->fields.size(); ++i) {
      auto &a = target->fields[i];
      addRegister(
          a.value, clk, reset, init ? init->fields[i].value : nullptr,
          name + "_" + (a.name.empty() ? std::to_string(i) : a.name.str()));
    }
  }

  void statement(Graphs &lib, E enable, unsigned depth = 0) {
    if (depth > 512)
      fail("excessive statement nesting");
    auto k = tag();
    if (k == 14)
      return;
    if (k == 6 || k == 7) {
      auto dst = expr();
      connect(dst, k == 6 ? expr() : nullptr, enable);
      return;
    }
    if (k == 8) {
      auto c = expr();
      auto parent = arm;
      DriveScope yes{conjunction(enable, c), {}};
      arm = &yes;
      for (auto n = count(); n; --n)
        statement(lib, yes.guard, depth + 1);
      auto n = count();
      if (n) {
        for (auto &[dest, value] : yes.first) {
          declaredUnder.erase(dest);
          value = std::exchange(dest->drive, nullptr);
        }
        DriveScope no{conjunction(enable, prim("not", {c})), {}};
        arm = &no;
        while (n--)
          statement(lib, no.guard, depth + 1);
        for (auto [dest, value] : yes.first) {
          auto other = dest->drive;
          if (!other || other->kind == Expr::Invalid)
            dest->drive = value;
          else {
            auto mux = make(Expr::Mux, dest->type);
            mux->widthVar = dest->widthVar;
            mux->args = ArrayRef<E>{c, value, other}.copy(arena);
            dest->drive = mux;
          }
        }
        for (auto entry : no.first)
          yes.first.insert(entry);
      }
      arm = parent;
      for (auto [dest, value] : yes.first) {
        if (parent) {
          declaredUnder[dest] = parent->guard;
          parent->first.insert({dest, nullptr});
        } else
          declaredUnder.erase(dest);
      }
      return;
    }
    auto name = str();
    E e;
    switch (k) {
    case 1:
      e = shape(Expr::Wire);
      break;
    case 2:
    case 3: {
      e = shape(Expr::Reg);
      auto clk = expr(), reset = k == 3 ? expr() : nullptr,
           init = k == 3 ? expr() : nullptr;
      addRegister(e, clk, reset, init, name.str());
      if (enable)
        leaves(e, [&](E q) { declaredUnder[q] = enable; });
      break;
    }
    case 4: {
      auto start = bytes;
      auto child = str();
      auto found = lib.find(child);
      if (found == lib.end())
        fail("missing module " + child);
      auto def = &found->second;
      e = clone(def->ports, Expr::Wire, true);
      instances.push_back({name, def, e, start.drop_back(bytes.size())});
      break;
    }
    case 5:
      e = expr();
      break;
    case 9: {
      auto &ram = memories[name];
      ram.name = name;
      ram.element = shape(Expr::Port);
      ram.depth = number();
      ram.sync = tag();
      ram.ruw = tag();
      if (ram.depth <= 0 || ram.ruw > 2)
        fail("invalid memory");
      return;
    }
    case 10: {
      auto key = str();
      auto it = memories.find(key);
      if (it == memories.end())
        fail("missing memory " + key);
      auto &ram = it->second;
      auto dir = tag();
      auto addr = expr(), clk = expr();
      e = clone(ram.element, Expr::Port);
      ram.accesses.push_back({e, addr, clk, enable ? enable : one, dir});
      break;
    }
    // This path emits synthesizable hardware. Chisel simulation diagnostics
    // have no data outputs. Count them for the lowering audit.
    case 11:
      ++prints;
      skipExpr();
      skipExpr();
      str();
      for (auto n = count(); n; --n)
        skipExpr();
      return;
    case 13:
      if (str() != "assert")
        unsupported("verification operation");
      ++assertions;
      skipExpr();
      skipExpr();
      skipExpr();
      str();
      return;
    default:
      unsupported("statement " + Twine(k));
    }
    vars[name] = e;
  }

  void parse(Graphs &lib) {
    one = literal(1, "1");
    zero = literal(1, "0");
    while (!bytes.empty())
      statement(lib, nullptr);
  }

  bool solve() {
    bool changed = false;
    for (auto e : pending) {
      auto t = evalType(e);
      if (t.width > 65536)
        unsupported(id + ": oversized expression");
      if (t.width > e->type.width || t.sign != e->type.sign) {
        e->type = t;
        changed = true;
      }
    }
    for (auto [sink, source] : widths) {
      auto w = source->bits().width;
      if (w > sink->type.width) {
        sink->type.width = w;
        changed = true;
      }
    }
    return changed;
  }

  // After the fixed point and annotation lookup, each body can use only
  // local widths. Drop parser and solver tables before allocating MLIR.
  void freezeWidths() {
    for (auto &e : pool)
      if (e.widthVar) {
        e.type = e.widthVar->type;
        e.widthVar = nullptr;
      }
    vars = {};
    declaredUnder = {};
    widths = decltype(widths){};
    pending = decltype(pending){};
  }
};
} // namespace direct::boom
