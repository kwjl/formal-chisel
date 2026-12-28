#include "cache_units.h"
#include <optional>
// Elaborate the rename pipeline from BOOM's Scala sources. The expression
// evaluator keeps host sequences separate from hardware Vecs, including when
// the same Scala map/zip/scan operates on both.
#include "execution.h"
#include "regfile.h"
#include "rename.h"
#include "rename_link.h"

namespace native::upstream {
namespace {
using namespace elab;
using Types = std::map<string, string>;

const std::map<string, int> counts = {{"LSU", 1},
                                      {"BoomCore", 1},
                                      {"Rob", 1},
                                      {"BoomFrontend", 1},
                                      {"FetchTargetQueue", 1},
                                      {"DecodeUnit", 1},
                                      {"BranchDecode", 1},
                                      {"FetchBuffer", 1},
                                      {"RenameBusyTable", 2},
                                      {"RenameMapTable", 2},
                                      {"RenameFreeList", 3},
                                      {"RenameStage", 2},
                                      {"PredRenameStage", 1},
                                      {"ImmRenameStage", 1}};

struct V {
  enum Kind { Int, Data, Signal, List, Inst, Pattern, Memory } kind;
  int i;
  string name, ty;
  vector<V> seq;
  V(int i = 0) : kind(Int), i(i) {}
  V(Kind k, string id = {}, string t = {})
      : kind(k), i(0), name(std::move(id)), ty(std::move(t)) {}
  int host() const {
    if (kind != Int)
      reject("expected Scala Int, got " + name);
    return i;
  }
  int count() const {
    if (host() < 0 || i > 4096)
      reject("invalid sequence length");
    return i;
  }
  const string &ref() const {
    if (kind != Signal)
      reject("expected hardware value, got " + name);
    return name;
  }
  const string &data() const {
    if (kind != Data)
      reject("expected Chisel type, got " + name);
    return ty;
  }
  bool vectorType() const { return ty.starts_with("Vec("); }
  int size() const {
    if (kind == List)
      return int(seq.size());
    if (vectorType())
      return number(ty.substr(4, ty.find(',') - 4));
    reject("expected Vec or Scala collection, got " + name);
  }
  string element() const {
    if (!vectorType())
      reject("not a Vec type " + ty);
    auto start = ty.find(',') + 2;
    return ty.substr(start, ty.size() - start - 1);
  }
  int width() const {
    if (ty.size() <= 1 || (ty[0] != 'U' && ty[0] != 'S'))
      reject("expected known width for " + name + " (" + ty + ")");
    return number(ty.substr(1));
  }
  V at(int n) const {
    if (n < 0 || n >= size())
      reject("index outside collection " + name);
    return kind == List ? seq[n] : V(Signal, index(name, n), element());
  }
  vector<V> values() const {
    if (kind == List)
      return seq;
    vector<V> out;
    for (int j = 0; j < size(); ++j)
      out.push_back(at(j));
    return out;
  }
};

V data(const string &t) { return V(V::Data, "", t); }
V hw(const string &path, const string &t = "U1") {
  return V(V::Signal, path, t);
}
V tuple(V a, V b) {
  V result(V::List);
  result.seq = {std::move(a), std::move(b)};
  return result;
}
string vecOf(int n, const string &type) {
  if (n < 0 || n > 4096)
    reject("invalid vector length");
  return "Vec(" + to_string(n) + ", " + type + ")";
}
string join(const string &a, const string &b) {
  return a.empty() ? b : b.empty() ? a : a + "_" + b;
}
V uintLit(int n, int w = 0) {
  if (!w)
    w = std::max(1, int(std::bit_width(unsigned(n))));
  return hw(literal(n, w), bits(w));
}
// Construct wide one-hot and Fill literals without narrowing host arithmetic.
V maskLit(int width, int one = -1) {
  if (width <= 0 || width > 128 || one >= width)
    reject("unsupported literal width");
  using Wide = unsigned __int128;
  Wide x = one < 0 ? ~Wide(0) >> (128 - width) : Wide(1) << one;
  string s;
  do {
    s = char('0' + x % 10) + s;
    x /= 10;
  } while (x);
  return hw(s + ".U(" + to_string(width) + ".W)", bits(width));
}
using Vars = std::map<string, V>;

struct Inputs {
  Program &p;
  Factory stage, busy, map, free, fetch, ftq, rob, front, cpu;
  Source util, micro, constants;
  // Parsed Scala belongs to this elaboration. Several generators share Rocket
  // definitions and method spans must remain valid after a caller returns.
  std::map<fs::path, Source> imports;
  const Source &load(const fs::path &file) {
    return imports.try_emplace(file, file).first->second;
  }
  std::map<string, Types> members;
  std::map<string, vector<string>> order;
  std::map<string, int> serial;
  std::map<string, Code> functions;
  Vars shared;
  // A Rocket-only generator imports its own Scala definitions. Leave the
  // BOOM factories unbound so Rocket doesn't require an unrelated checkout.
  explicit Inputs(Program &p)
      : p(p), stage(p), busy(p), map(p), free(p), fetch(p), ftq(p), rob(p),
        front(p), cpu(p) {}
  Inputs(Program &p, const Tree &t)
      : p(p), stage(p, t.boom / "exu/rename/rename-stage.scala"),
        busy(p, t.boom / "exu/rename/rename-busytable.scala"),
        map(p, t.boom / "exu/rename/rename-maptable.scala"),
        free(p, t.boom / "exu/rename/rename-freelist.scala"),
        fetch(p, t.boom / "ifu/fetch-buffer.scala"),
        ftq(p, t.boom / "ifu/fetch-target-queue.scala"),
        rob(p, t.boom / "exu/rob.scala"),
        front(p, t.boom / "ifu/frontend.scala"),
        cpu(p, t.boom / "exu/core.scala"), util(t.boom / "util/util.scala"),
        micro(t.boom / "common/micro-op.scala"),
        constants(t.boom / "common/consts.scala") {
    Code src = util.root;
    for (size_t i = 0; i + 2 < src.size(); ++i) {
      if (src[i].text != "object" || src[i + 2].text != "{")
        continue;
      auto id = src[i + 1].text;
      if (id != "ImmGenRm" && id != "ImmGenTyp" && id != "MaskUpper" &&
          id != "ImmGen" && id != "SelectFirstN" &&
          id != "GetNewUopAndBrMask" && id != "WrapInc" && id != "WrapDec" &&
          id != "MaskLower" && id != "Sext" && id != "IsOlder" &&
          id != "IsYoungerMask" && id != "GetNewBrMask" &&
          id != "IsKilledByBranch" && id != "AlignPCToBoundary" &&
          id != "maskMatch")
        continue;
      Code rest = src[i + 2].args;
      auto pos = find(rest, "def");
      if (pos == rest.size())
        reject("missing helper " + id);
      functions[id] = rest.subspan(pos);
      if (id == "IsKilledByBranch") {
        auto second = rest.subspan(pos + 1);
        functions["apply"] = second.subspan(find(second, "def"));
      }
    }
  }
  string addType(const string &id, const vector<string> &decl, Types fields) {
    if (!members.contains(id)) {
      auto nativeName =
          id == "BoomFrontendBundle" || id == "BoomFrontendIO" ||
          id == "FrontendPerfEvents" || id == "BranchPrediction" ||
          id == "BranchPredictionBundle" || id == "BranchPredictionRequest" ||
          id == "Exception" || id == "ExeUnitResp" || id == "CommitSignals" ||
          id == "CommitExceptionSignals" || id == "RobCompactUop" ||
          id == "DebugRobBundle" || id == "MicroOp" || id == "FetchBundle" ||
          id == "FPUCtrlSigs" || id == "FetchBufferResp" ||
          id == "GlobalHistory" || id == "FTQBundle" || id == "FTQInfo" ||
          id == "BranchPredictionUpdate" || id == "LSUCoreIO" ||
          id == "LSUDMemIO" || id == "LSUIO" || id == "LDQEntry" ||
          id == "STQEntry" || id == "BoomDCacheReq" || id == "BoomDCacheResp";
      auto key = nativeName ? "Frontend_" + id : id;
      record(p, key, decl);
      if (nativeName) {
        if (!p.bundles.contains(id))
          p.bundles[id] = p.bundles.at(key);
        else if (p.bundles.at(id).encoded != p.bundles.at(key).encoded)
          reject("incompatible linked payload " + id);
      }
      for (string entry : decl) {
        if (entry.starts_with("flip "))
          entry = entry.substr(5);
        order[id].push_back(entry.substr(0, entry.find(':')));
      }
      members.emplace(id, std::move(fields));
    } else if (members.at(id) != fields)
      reject("inconsistent type declaration " + id);
    return id;
  }
  string valid(const string &t) {
    return addType("RenameValid_" + t, {"valid: U1", "bits: " + t},
                   {{"valid", "U1"}, {"bits", t}});
  }
  Factory &file(const string &family) {
    if (family == "RenameBusyTable")
      return busy;
    if (family == "RenameMapTable")
      return map;
    if (family == "RenameFreeList")
      return free;
    if (family.ends_with("RenameStage"))
      return stage;
    reject("unknown rename module " + family);
  }
  const Factory *lsuSource = nullptr;
  const Factory *blockingSource = nullptr;
  const Factory *dcacheSource = nullptr;
  string filename(const Factory &f) const {
    require(!f.filename.empty(), "unbound source file");
    return f.filename;
  }
  string build(const string &family, const vector<V> &args);
};

Code nextStmt(Code &s) {
  if (s.empty())
    reject("missing statement");
  size_t i = 1;
  while (i < s.size()) {
    if (s[i].text == ";")
      break;
    if (s[i].line != s[i - 1].line && s[i].text != "." && s[i].text != "else" &&
        s[i].text != "||" && s[i].text != "|" && s[i].text != "&" &&
        s[i].text != "{" && s[i - 1].text != "|" && s[i - 1].text != "&&" &&
        s[i - 1].text != "||" && s[i - 1].text != "else" &&
        s[i - 1].text != ":=" && s[i - 1].text != "=" &&
        !(s[0].text == "if" && i == 2) && !(s[0].text == "for" && i == 2) &&
        s[i].text != "&&" && s[i].text != "+" && s[i].text != "-" &&
        s[i - 1].text != "+" && s[i - 1].text != "++" &&
        !(s[i].text == "(" && !s[i - 1].args.empty() &&
          s[i - 1].args.back().line == s[i].line))
      break;
    ++i;
  }
  Code line = s.first(i);
  s = s.subspan(i);
  if (!s.empty() && s[0].text == ";")
    s = s.subspan(1);
  return line;
}

struct Run : Eval {
  std::function<V(Reader &, string)> instantiateSource;
  int collectionBase = 0;
  vector<rename_decode::Case> *proofs = nullptr;
  rename_decode::Table minimize(const std::map<string, string> &rows,
                                const string &defaults) {
    auto table = rename_decode::minimize(rows, defaults);
    if (proofs)
      proofs->push_back({rows, table});
    return table;
  }
  std::function<string(const string &, const string &, const vector<string> &)>
      cache;
  vector<string> load;
  bool isLsu() const { return &factory == input.lsuSource; }
  void lsu(const Tree &, const Boundary &, const Value &);
  V lsuInstance(Reader &, const string &, const string &);
  void dcache(const Tree &, const Boundary &, const Value &);
  bool rocketCacheImpl = false;
  void rocketCache(const Tree &, const Boundary &, const Value &,
                   const string &);
  bool cacheStatement(Code);
  std::optional<V> cacheExpression(Code, const string &, const string &);
  Inputs &input;
  Vars vars;
  // A call or loop shadows just its parameters and local declarations. Move
  // any previous map nodes aside and restore them on lexical exit. Mutations
  // of captured Scala vars still reach the enclosing environment.
  struct Frame {
    Run &scope;
    size_t base;
    explicit Frame(Run &scope) : scope(scope), base(scope.shadows.size()) {
      ++scope.depth;
    }
    Frame(const Frame &) = delete;
    ~Frame() {
      while (scope.shadows.size() > base) {
        auto &[name, prior, writable] = scope.shadows.back();
        scope.vars.erase(name);
        if (!prior.empty())
          scope.vars.insert(std::move(prior));
        if (writable)
          scope.mutableVars.insert(name);
        else
          scope.mutableVars.erase(name);
        scope.shadows.pop_back();
      }
      --scope.depth;
    }
  };
  size_t depth = 0;
  struct Shadow {
    string name;
    Vars::node_type prior;
    bool writable;
  };
  vector<Shadow> shadows;
  void declare(const string &name, V value, bool writable = false) {
    if (depth)
      shadows.push_back({name, vars.extract(name), mutableVars.contains(name)});
    if (writable)
      mutableVars.insert(name);
    else
      mutableVars.erase(name);
    vars[name] = std::move(value);
  }
  Code bypass;
  string prefix, returnName, returnAs;
  std::map<string, string> sourceNames;
  std::set<string> mutableVars, inferredWidths;
  std::set<string> allocated;
  string fresh(const string &id) {
    string key;
    do {
      key = Eval::fresh(id);
    } while (!allocated.insert(key).second);
    return key;
  }
  Run(Inputs &in, Factory &f) : Eval(f, {}), input(in), vars(in.shared) {}
  const V &lookup(const string &id) const {
    if (!vars.contains(id))
      reject("unknown Scala identifier " + id);
    return vars.at(id);
  }
  int integer(const string &id) const { return lookup(id).host(); }
  V node(const string &sc, const string &rhs, const string &bind = "",
         const string &ty = "U1") {
    return hw(op(sc, rhs, bind).name, ty);
  }
  V extract(const V &x, int hi, int lo, const string &sc,
            const string &bind = "") {
    if (isLsu() && x.ref().find(".U(") != string::npos && hi < 31 && hi >= lo &&
        lo >= 0) {
      auto raw = number(x.ref().substr(0, x.ref().find(".")));
      return uintLit((unsigned(raw) >> lo) & ((1u << (hi - lo + 1)) - 1),
                     hi - lo + 1);
    }
    return hw(bitsAt(sc, sig(x.ref()), hi, lo, bind).name, bits(hi - lo + 1));
  }
  V logic(const string &o, const V &a, const V &b, const string &sc,
          const string &bind = "") {
    if (a.ty == "ClientMetadata" && b.ty == "ClientMetadata" && o == "===")
      return node(sc, "eq(" + a.ref() + ".state, " + b.ref() + ".state)", bind);
    if (a.kind == V::Int && b.kind == V::Int) {
      if (o == "<<") {
        require(b.i >= 0 && b.i < 30 && a.i >= 0 && a.i <= (0x7fffffff >> b.i),
                "host shift");
        return a.i << b.i;
      }
      if (o == ">=")
        return int(a.i >= b.i);
      if (o == "max")
        return std::max(a.i, b.i);
      if (o == "||")
        return int(a.i || b.i);
      if (o == "|")
        return a.i | b.i;
      if (o == "<=")
        return int(a.i <= b.i);
      auto z = binary(o, a.i, b.i, sc, bind);
      if (z.kind == Val::List) {
        V list(V::List);
        for (auto &x : z.seq)
          list.seq.emplace_back(x.integer());
        return list;
      }
      return z.integer();
    }
    if ((o == "===" || o == "=/=") && a.ty == "GlobalHistory" && b.ty == a.ty) {
      Frame fields(*this);
      for (auto &[key, _] : input.members.at(a.ty))
        declare(key, member(a, key, sc, ""));
      declare("this", a);
      auto z = apply(input.functions.at("history" + o), {b}, sc, bind);
      return z;
    }
    if (o == "===" && a.kind == V::Pattern)
      return logic(o, b, a, sc, bind);
    if (o == ">")
      return node(sc, "gt(" + a.ref() + ", " + b.ref() + ")", bind);
    if (o == ">=")
      return node(sc, "geq(" + a.ref() + ", " + b.ref() + ")", bind);
    if (o == "===" && b.kind == V::Pattern) {
      uint32_t mask = 0, raw = 0;
      if (b.name.size() > 32 || b.name.empty())
        reject("invalid comparison pattern");
      for (char digit : b.name) {
        mask = (mask << 1) | (digit != '?');
        raw = (raw << 1) | (digit == '1');
      }
      auto lit = [](uint32_t n) {
        return to_string(n) + ".U(" +
               to_string(std::max(1, int(std::bit_width(n)))) + ".W)";
      };
      auto masked = node(sc, "and(" + a.ref() + ", " + lit(mask) + ")");
      return node(sc, "eq(" + lit(raw) + ", " + masked.ref() + ")", bind);
    }
    if (o == ">>" && a.ty.starts_with("S"))
      return node(sc, "shr(" + a.ref() + ", " + to_string(b.count()) + ")",
                  bind, "S" + to_string(std::max(1, a.width() - b.count())));
    if (a.ty.starts_with("S") && b.ty.starts_with("S") &&
        (o == "+" || o == "&" || o == "|")) {
      auto t = "S" + to_string(std::max(a.width(), b.width()));
      auto z = node(sc, string(o == "+"   ? "add"
                               : o == "|" ? "or"
                                          : "and") +
                            "(" + a.ref() + ", " + b.ref() + ")");
      if (o == "+") {
        z = node(sc, "tail(" + z.ref() + ", 1)",
                 linked || instantiateSource ? "" : bind, t);
        if (!linked && !instantiateSource)
          return z;
      }
      return node(sc, "asSInt(" + z.ref() + ")", bind, t);
    }
    if (o == "+" || o == "-") {
      auto z = node(sc, string(o == "+" ? "add" : "sub") + "(" + a.ref() +
                            ", " + b.ref() + ")");
      return node(sc, "tail(" + z.ref() + ", 1)", bind,
                  bits(std::max(a.width(), b.width())));
    }
    if (o == "^")
      return node(sc, "xor(" + a.ref() + ", " + b.ref() + ")", bind,
                  bits(std::max(a.width(), b.width())));
    if (o == ">>" && b.kind != V::Int)
      return node(sc, "dshr(" + a.ref() + ", " + b.ref() + ")", bind, a.ty);
    if (o == "<<" && b.kind == V::Int)
      return node(sc, "shl(" + a.ref() + ", " + to_string(b.count()) + ")",
                  bind, bits(a.width() + b.count()));
    if (o == "<<" && b.width() > 12)
      reject("unsupported dynamic shift width");
    if (o == "<<")
      return node(sc, "dshl(" + a.ref() + ", " + b.ref() + ")", bind,
                  bits(a.width() + (1 << b.width()) - 1));
    if (o == "==" || o == "!=")
      reject("host equality on Chisel value");
    bool mask = o == "|" || o == "&";
    auto t = mask && (a.ty == "U" || b.ty == "U") ? "U"
             : mask      ? bits(std::max(a.width(), b.width()))
             : o == ">>" ? bits(std::max(1, a.width() - b.count()))
                         : "U1";
    if (o == "<=")
      return node(sc, "leq(" + a.ref() + ", " + b.ref() + ")", bind);
    auto z = binary(o, sig(a.ref()), b.kind == V::Int ? Val(b.i) : sig(b.ref()),
                    sc, bind);
    return hw(z.signal(), t);
  }
  V mux(const V &en, const V &a, const V &b, const string &sc,
        const string &bind = "") {
    string ty = a.ty;
    if (a.ty == "U" || b.ty == "U")
      ty = "U";
    else if (a.ty != b.ty)
      ty = a.ty.substr(0, 1) + to_string(std::max(a.width(), b.width()));
    auto result =
        node(sc, "mux(" + en.ref() + ", " + a.ref() + ", " + b.ref() + ")",
             bind, ty);
    if (isLsu() &&
        (inferredWidths.contains(a.name) || inferredWidths.contains(b.name)))
      inferredWidths.insert(result.name);
    return result;
  }
  V reduce(const vector<V> &xs, const string &o, const string &sc,
           const string &bind = "") {
    if (xs.empty())
      reject("empty reduction");
    auto v = xs[0];
    for (size_t i = 1; i < xs.size(); ++i)
      v = logic(o, v, xs[i], sc, i + 1 == xs.size() ? bind : "");
    return v;
  }
  vector<V> unpack(const V &x, const string &sc) {
    if (x.kind == V::List || x.vectorType())
      return x.values();
    vector<V> lanes;
    for (int j = 0; j < x.width(); ++j) {
      if (x.name.starts_with("0.U("))
        lanes.push_back(uintLit(0));
      else
        lanes.push_back(extract(x, j, j, sc));
    }
    return lanes;
  }
  V concatenate(std::span<const V> lanes, const string &sc, const string &bind,
                const string &suffix = "") {
    auto name = suffix.empty() ? bind : join(sc, suffix);
    if (lanes.empty())
      reject("empty Cat");
    if (lanes.size() == 1) {
      auto x = lanes.front();
      return x.ty.starts_with("S")
                 ? node(sc, "asUInt(" + x.ref() + ")", name, bits(x.width()))
                 : x;
    }
    auto half = lanes.size() / 2;
    auto lo = concatenate(lanes.first(half), sc, "", join(suffix, "lo"));
    auto hi = concatenate(lanes.subspan(half), sc, "", join(suffix, "hi"));
    return node(sc, "cat(" + hi.ref() + ", " + lo.ref() + ")", name,
                bits(hi.width() + lo.width()));
  }
  V encode(const V &x, const string &sc, const string &bind = "") {
    int n = x.width();
    if (n == 2)
      return extract(x, 1, 1, sc, bind);
    if (n < 2)
      reject("unsupported one-hot width");
    int k = std::bit_floor(unsigned(n - 1));
    auto hi = extract(x, n - 1, k, sc, join(sc, "hi"));
    auto lo = extract(x, k - 1, 0, sc, join(sc, "lo"));
    auto bit = node(sc, "orr(" + hi.ref() + ")");
    auto low = encode(logic("|", hi, lo, sc), sc);
    return node(sc, "cat(" + bit.ref() + ", " + low.ref() + ")", bind,
                bits(1 + low.width()));
  }
  V priority(const V &arg, const string &sc, const string &bind, bool reverse) {
    bool list = arg.kind == V::List;
    auto lanes = unpack(arg, sc);
    int n = lanes.size();
    V result = uintLit(0, n);
    auto prefix = list ? join(sc, "enc") : sc;
    for (int i = n - 1; i >= 0; --i)
      result = mux(lanes[i], maskLit(n, i), result, prefix,
                   i      ? ""
                   : list ? prefix
                          : bind);
    if (!list)
      return result;
    V out(V::List);
    out.seq.resize(n);
    for (int i = 0; i < n; ++i) {
      int j = reverse ? n - 1 - i : i;
      out.seq[j] = extract(result, i, i, sc,
                           bind.empty() ? "" : bind + "_" + to_string(j));
    }
    return out;
  }
  V muxOne(const vector<V> &controls, const vector<V> &parts, const string &sc,
           const string &bind = "") {
    if (parts.empty() || controls.size() != parts.size())
      reject("one-hot mux size mismatch");
    if (parts.size() == 1)
      return parts[0];
    auto &first = parts[0];
    if (first.vectorType() || input.order.contains(first.ty)) {
      auto id = fresh(sc.empty() ? "_WIRE" : "_" + sc + "_WIRE");
      m().def(id, "Wire(" + first.ty + ")");
      auto muxField = [&](const string &suffix, const string &t) {
        vector<V> child;
        for (auto &part : parts)
          child.push_back(hw(part.ref() + suffix, t));
        auto v = muxOne(controls, child, sc);
        m().assign(id + suffix, v.ref());
      };
      if (first.vectorType()) {
        for (int i = 0; i < first.size(); ++i)
          muxField(index("", i), first.element());
      } else {
        auto &fields = input.order.at(first.ty);
        for (auto it = fields.rbegin(); it != fields.rend(); ++it)
          muxField("." + *it, input.members.at(first.ty).at(*it));
      }
      return hw(id, first.ty);
    }
    if (first.ty.starts_with("S")) {
      auto cast = [&](V t) {
        auto id = fresh(sc.empty() ? "_WIRE" : "_" + sc + "_WIRE");
        m().def(id, "Wire(" + first.ty + ")");
        auto u = node(sc, "asUInt(" + t.ref() + ")");
        m().assign(id, node(sc, "asSInt(" + u.ref() + ")").ref());
        return hw(id, first.ty);
      };
      vector<V> terms;
      for (auto &t : parts)
        terms.push_back(cast(t));
      for (size_t j = 0; j < parts.size(); ++j)
        terms[j] = mux(controls[j], terms[j], hw("(0).S(1.W)", "S1"), sc);
      return cast(reduce(terms, "|", sc));
    }
    vector<V> terms;
    for (size_t i = 0; i < parts.size(); ++i)
      terms.push_back(mux(controls[i], parts[i], uintLit(0), sc));
    auto z = reduce(terms, "|", sc);
    auto id = fresh(!bind.empty() ? bind
                    : sc.empty()  ? "_WIRE"
                                  : "_" + sc + "_WIRE");
    m().def(id, "Wire(" + z.ty + ")");
    m().assign(id, z.ref());
    return hw(id, z.ty);
  }
  void checkExceptions(Code &body);
  void decodeUnit(const Tree &, Code, Code, Code);
  const Tree *tree = nullptr;
  const Value *coreValue = nullptr;
  LinkedTypes *linked = nullptr;
  std::map<string, Vars> instanceParams;
  struct EventSet {
    Code gate;
    vector<Code> calls;
    V hits;
  };
  vector<EventSet> events;
  void performance(Code);
  V eventCheck(V, const string &);
  V coreInstance(Reader &, Reader &, const string &, const string &);
  V linkCore(const string &, const string &, const Vars &);
  void coreBody(const Tree &, const Boundary &, const Value &, Code);
  string resetOverride;
  Types frontModules;
  void frontend(const Tree &, const Boundary &, const Value &, Code);
  V frontInstance(Reader &, const string &);
  void branchDecode(const Tree &);
  V pla(const string &, const V &, const rename_decode::Table &);
  string kind(Code code, bool &flip);
  string bundle(Code body, const string &id);
  V make(const string &id, Code args, const string &sc, const string &bind,
         bool reverse = false);
  V apply(Code method, const vector<V> &args, const string &sc,
          const string &bind);
  V member(V base, const string &name, const string &sc, const string &bind);
  V sequence(V base, Reader &r, const string &name, const string &sc,
             const string &bind);
  V value(Code c, const string &sc = "", const string &bind = "");
  void unpackPattern(Code pat, const V &v);
  void connect(const V &dst, const V &src);
  V block(Code c, bool returns = false, const string &bind = "");
  void execute(Code c);
  void when(Reader &r);
};

string Run::bundle(Code body, const string &id) {
  vector<string> decl;
  Types fields;
  while (!body.empty()) {
    Reader field{nextStmt(body)};
    field.need("val");
    auto name = field.next().text;
    field.need("=");
    bool flip = false;
    string t;
    try {
      t = kind(field.code, flip);
    } catch (const std::exception &e) {
      reject("bundle " + id + " field " + name + ": " + e.what());
    }
    if (!fields.emplace(name, t).second)
      reject("duplicate field " + name);
    decl.push_back((flip ? "flip " : "") + name + ": " + t);
  }
  return input.addType(id, decl, fields);
}

string Run::kind(Code code, bool &flip) {
  Reader r{code};
  if (r.take("Input") || r.take("Output") || r.take("Flipped")) {
    flip = code[0].text != "Output";
    auto t = kind(r.need("("), flip);
    r.done();
    return t;
  }
  if (r.take("new")) {
    auto cls = r.next().text;
    if (cls == "boom" && r.code.size() > 1 && r.code[1].text == "v3") {
      for (string x : {".", "v3", ".", "common", "."})
        r.need(x);
      cls = r.next().text;
    }
    if (instantiateSource && cls == "tile") {
      r.need(".");
      auto cls = r.next().text;
      require(input.p.bundles.contains(cls), "unknown tile class " + cls);
      return cls;
    }
    if (instantiateSource && cls == "RegisterFileWritePort") {
      auto args = split(r.need("("));
      require(value(args.at(0)).count() == integer("fpregSz") &&
                  value(args.at(1)).count() == integer("fLen") + 1,
              "register-file write width");
      return cls;
    }
    if (instantiateSource && cls == "FuncUnitReq")
      return cls;
    if (cls == "CtrlSignals" || cls == "BrResolutionInfo")
      return cls;
    if (isLsu()) {
      if (cls == "rocket") {
        r.need(".");
        cls = r.next().text;
      }
      if (cls == "TLBundleC") {
        Reader arg{r.need("(")};
        arg.need("edge");
        arg.need(".");
        arg.need("bundle");
        arg.done();
        r.done();
        return cls;
      }
    }
    if (cls == "DecoupledIO")
      return kind(code.subspan(1), flip);
    if (cls == "Bundle" || cls == "BoomBundle") {
      if (cls == "BoomBundle") {
        Reader{r.need("(")}.done();
        Reader p{r.need("(")};
        p.need("p");
        p.done();
      }
      auto body = r.need("{");
      r.done();
      return bundle(body, "RenameRecord" + to_string(input.members.size()));
    }
    auto args = r.is("(") ? split(r.need("(")) : vector<Code>{};
    if (linked) {
      if (cls == "freechips" || cls == "boom") {
        r.need(".");
        r.need(cls == "boom" ? "v4" : "rocketchip");
        r.need(".");
        auto pack = r.next().text;
        require(pack == "ifu" || pack == "lsu" || pack == "rocket" ||
                    pack == "tile",
                "unknown core import");
        r.need(".");
        auto id = r.next().text;
        if (r.is("(")) {
          auto expr = r.need("(");
          if (!expr.empty())
            require(value(expr).host() == 0, "unsupported core argument");
        }
        r.done();
        require(input.p.bundles.contains(id), "unknown linked core type " + id);
        return id;
      }
      if (cls == "ExeUnitResp" && args.size() == 1 &&
          value(args[0]).count() == integer("xLen")) {
        r.done();
        return "ExeUnitResp_2";
      }
      if (input.p.bundles.contains(cls)) {
        r.done();
        return cls;
      }
    }
    if (cls == "freechips") {
      r.need(".");
      r.need("rocketchip");
      r.need(".");
      if (r.take("rocket")) {
        r.need(".");
        auto id = r.next().text;
        if (id != "MStatus" && id != "CSRDecodeIO")
          reject("unknown CSR type");
        if (r.is("("))
          Reader{r.need("(")}.done();
        r.done();
        return id;
      }
      r.need("tile");
      r.need(".");
      r.need("FPUCtrlSigs");
      if (r.is("("))
        Reader{r.need("(")}.done();
      r.done();
      return "FPUCtrlSigs";
    }
    r.done();
    if (cls == "TLBResp") {
      require(args.size() == 1 &&
                  value(args[0]).count() == width(integer("fetchBytes")),
              "TLB response geometry");
      return cls;
    }
    if (cls == "BoomDCacheReq")
      return cls;
    if (cls == "ICacheErrors")
      return "FrontendErrors";
    if (cls == "BoomFrontendIO" || cls == "FrontendPerfEvents" ||
        cls == "TLBPTWIO" || cls == "MStatus" || cls == "SFenceReq" ||
        cls == "BP" || cls == "BranchPrediction" ||
        cls == "BranchPredictionBundle" || cls == "BranchPredictionRequest")
      return cls;
    if (cls == "ValidIO") {
      if (instantiateSource && args.size() == 1 &&
          find(args[0], "FFlagsResp") < args[0].size())
        return "Valid_FFlagsResp";
      require(args.size() == 1, "ValidIO type arity");
      return input.valid(kind(args[0], flip));
    }
    if (cls == "DebugRenameStageIO") {
      Run nested(input, input.stage);
      nested.vars["numPhysRegs"] = value(args.at(0));
      return nested.bundle(classBody(input.stage.source.root, cls),
                           cls + "_size" +
                               to_string(nested.integer("numPhysRegs")));
    }
    if (cls == "ExeUnitResp" && &factory == &input.stage) {
      require(args.size() == 1 && value(args[0]).host() == integer("xLen"),
              "rename ExeUnitResp width");
      return "ExeUnitResp_2";
    }
    if (cls == "ExeUnitResp") {
      require(args.size() == 1 && value(args[0]).host() == integer("dataWidth"),
              "ExeUnitResp width");
      return cls;
    }
    if (cls == "Exception" || cls == "CommitSignals" ||
        cls == "CommitExceptionSignals" || cls == "RobCompactUop" ||
        cls == "DebugRobBundle")
      return cls;
    if (cls == "FTQBundle" || cls == "FTQInfo" ||
        cls == "BranchPredictionUpdate" || cls == "BranchDecodeSignals" ||
        cls == "FetchBundle" || cls == "FetchBufferResp" ||
        cls == "GlobalHistory")
      return cls;
    if (cls == "MicroOp" || cls == "BrUpdateInfo" || cls == "Wakeup") {
      if (!args.empty())
        reject("unexpected payload parameters");
      return cls;
    }
    auto &source = cls == "BusyResp" ? input.busy.source : input.map.source;
    Reader decl{classDecl(source.root, cls)};
    auto params = decl.is("(") ? split(decl.need("(")) : vector<Code>{};
    if (params.size() != args.size())
      reject("incorrect Bundle arguments");
    Run nested(input, factory);
    string id = "RenameRecord_" + cls;
    for (size_t i = 0; i < args.size(); ++i) {
      Reader param{params[i]};
      param.need("val");
      auto key = param.next().text;
      param.need(":");
      param.need("Int");
      param.done();
      auto val = value(args[i]);
      nested.vars[key] = val;
      id += "_" + to_string(val.count());
    }
    decl.need("extends");
    decl.need("Bundle");
    return nested.bundle(decl.need("{"), id);
  }
  auto f = r.next().text;
  auto call = r.need("(");
  r.done();
  if (f == "Decoupled" || f == "DecoupledIO") {
    auto elem = kind(call, flip);
    if (isLsu() && elem.starts_with("Vec("))
      return input.addType("RenameDecoupled_LSU",
                           {"flip ready: U1", "valid: U1", "bits: " + elem},
                           {{"ready", "U1"}, {"valid", "U1"}, {"bits", elem}});
    return input.addType("RenameDecoupled_" + elem,
                         {"flip ready: U1", "valid: U1", "bits: " + elem},
                         {{"ready", "U1"}, {"valid", "U1"}, {"bits", elem}});
  }
  if (f == "FlushTypes" && call.empty())
    return bits(integer("SZ"));
  if ((f == "UInt" || f == "Bits") && call.empty())
    return "U";
  if (f == "Vec") {
    auto a = split(call);
    if (a.size() != 2)
      reject("bad Vec constructor");
    auto n = value(a[0]).count();
    return vecOf(n, kind(a[1], flip));
  }
  if (f == "Valid" && instantiateSource &&
      find(call, "RegisterFileWritePort") < call.size())
    return "Valid_" + kind(call, flip);
  if (f == "Valid")
    return input.valid(kind(call, flip));
  if (f == "Bool" && call.empty())
    return "U1";
  if (call.size() >= 2 && call[0].text == "width" && call[1].text == "=")
    call = call.subspan(2);
  if (f == "Bits" || f == "UInt")
    return bits(value(call).count());
  reject("unsupported Chisel type " + f);
}

// The LSU and its local helpers are interpreted in a fresh lexical scope.
// Its child modules publish their public Bundle types through LinkedTypes.
Code objectBody(Code, const string &);
void Run::lsu(const Tree &t, const Boundary &b, const Value &tile) {
  auto &core = tile.at("core");
  tree = &t;
  coreValue = &core;
  auto &p = input.p;
  LinkedTypes types(p);
  linked = &types;
  auto root = Code(factory.source.root);
  auto body = classBody(root, "LSU");
  for (string key : {"numLdqEntries", "numStqEntries", "nBreakpoints", "nPMPs"})
    vars[key] = core.at(key).asInt();
  for (string key :
       {"enableFastLoadUse", "enableStLdForwarding",
        "enableCompactingLSUDuringDispatch", "enableLoadToStoreForwarding"})
    vars[key] = int(core.at(key).asBool());
  vars["MEMTRACE_PRINTF"] = int(core.at("enableMemtracePrintf").asBool());
  vars["paddrBits"] = int(b.addressBits ? b.addressBits : 32);
  vars["corePAddrBits"] = vars.at("paddrBits");
  vars["coreDataBytes"] = integer("xLen") / 8;
  vars["coreDataBits"] = integer("xLen");
  vars["corePgIdxBits"] = 12;
  vars["blockOffBits"] = width(tile.at("dcache").at("blockBytes").asInt());

  auto &csr = input.load(t.rocket / "rocket/CSR.scala");
  auto &cmd = input.load(t.rocket / "rocket/Consts.scala");
  auto &amo = input.load(t.rocket / "rocket/AMOALU.scala");

  vars["CSR_debugTriggerCause"] =
      value(definition(objectBody(csr.root, "CSR"), "debugIntCause", "def"));
  vars["M_SFENCE"] = value(
      definition(classBody(cmd.root, "MemoryOpConstants"), "M_SFENCE", "def"));
  auto import = [&](Code from, string id, string alias = "") {
    for (size_t i = 0; i + 1 < from.size(); ++i)
      if (from[i].text == "def" && from[i + 1].text == id) {
        auto code = from.subspan(i);
        input.functions[alias.empty() ? id : alias] = nextStmt(code);
        return;
      }
    reject("missing LSU helper " + id);
  };
  for (string id : {"WrapIncWCarry", "AgePriorityEncoder", "RotateL1"})
    import(objectBody(input.util.root, id), "apply", id);
  for (string id :
       {"GetRealLSQIdx", "GetLSQIdxCarry", "IdxAgeYoungerThan", "IdxAgeEq",
        "IdxAgeYt", "IdxAgeYe", "IdxAgeOt", "IdxAgeOe", "IsOlderLSU",
        "SafeRegNext", "EntryValidFromAge", "WrapAddWCarryWidth",
        "LSUAgePriorityEncoder", "GenByteMask", "ForwardingAgeLogic"})
    import(objectBody(root, id), "apply", id);
  import(objectBody(root, "LSUAgePriorityEncoder"), "_private_helper");
  import(classBody(amo.root, "StoreGen"), "genData", "storeData");
  import(classBody(amo.root, "LoadGen"), "genData", "loadData");
  Scala widthMap(readSource(t.boom / "lsu/lsu.scala"));
  widthMap.seek(
      "def widthMap[T <: Data](f:Int=>T)=VecInit((0 until lsuWidth).map(f))");
  Scala sizes(readSource(t.rocket / "rocket/AMOALU.scala"));
  sizes.seek("class StoreGen");
  sizes.seek("val size=Wire(UInt(log2Up(log2Up(maxSize)+1).W)) size:=typ val "
             "dat_padded=dat.pad(maxSize*8)");
  sizes.seek("def data=genData(0)");
  sizes.seek("class LoadGen");
  sizes.seek("private val size=new StoreGen(typ,addr,dat,maxSize).size");
  sizes.seek("def data=genData(0)");
  // Verify the Chisel declarations against their imported payload types.
  auto base = classBody(input.micro.root, "HasBoomUOP");
  auto key = nextStmt(base);
  for (string cls :
       {"LDQEntry", "STQEntry", "BoomDCacheReq", "BoomDCacheResp"}) {
    auto fields = classBody(root, cls);
    vector<Node> inherited(key.begin(), key.end());
    inherited.insert(inherited.end(), fields.begin(), fields.end());
    bundle(inherited, cls);
  }
  for (string cls : {"LSUDMemIO", "LSUCoreIO", "LSUIO"}) {
    input.members.erase(cls);
    input.order.erase(cls);
    bundle(classBody(root, cls), cls);
  }
  auto logic = classBody(root, "ForwardingAgeLogic");
  Reader ioAge{nextStmt(logic)};
  ioAge.need("val");
  ioAge.need("io");
  ioAge.need("=");
  ioAge.need("IO");
  vars["n"] = integer("numStqEntries");
  bool direction = false;
  input.members["CoreInstance_ForwardingAgeLogic"]["io"] =
      kind(ioAge.need("("), direction);
  ioAge.done();
  vars.erase("n");
  Reader decl{nextStmt(body)};
  for (string w : {"val", "io", "=", "IO"})
    decl.need(w);
  bool flip = false;
  auto ty = kind(decl.need("("), flip);
  decl.done();
  require(ty == "LSUIO", "LSU IO type");
  Module mod(p, "LSU", "LSU", "io", ty);
  module = &mod;
  vars["io"] = hw("io", ty);
  vars["reset"] = hw("reset", "Reset");
  for (string type :
       {"HellaCacheExceptions", "HellaCacheReq", "HellaCacheWriteData",
        "TLBExceptions", "TLBResp", "AlignmentExceptions"}) {
    for (auto &f : types.fields(type)) {
      input.members[type][f.name] = f.type;
      input.order[type].push_back(f.name);
    }
  }
  block(body);
  input.serial["LSU"] = 1;
}

V Run::lsuInstance(Reader &ctor, const string &sc, const string &bind) {
  ctor.need("new");
  auto name = ctor.next().text;
  if (name == "rocket") {
    ctor.need(".");
    name = ctor.next().text;
  }
  auto args = split(ctor.need("("));
  ctor.done();
  string key = name;
  if (name == "NBDTLB") {
    require(args.size() == 3, "DTLB configuration");
    Reader mode{args[0]};
    mode.need("instruction");
    mode.need("=");
    require(!value(mode.code).host(), "data TLB required");
    Reader size{args[1]};
    size.need("lgMaxSize");
    size.need("=");
    require(value(size.code).host() == 3, "DTLB word size");
    Reader cfg{args[2]};
    cfg.need("rocket");
    cfg.need(".");
    cfg.need("TLBConfig");
    Reader geom{cfg.need("(")};
    cfg.done();
    for (string w : {"dcacheParams", ".", "nTLBSets", ",", "dcacheParams", ".",
                     "nTLBWays"})
      geom.need(w);
    geom.done();
  } else if (name == "BreakpointUnit") {
    require(args.size() == 1 &&
                value(args[0]).host() == integer("nBreakpoints"),
            "breakpoint geometry");
  } else if (name == "ForwardingAgeLogic") {
    require(args.size() == 1 &&
                value(args[0]).host() == integer("numStqEntries"),
            "forwarding geometry");
  } else {
    require(args.size() == 2, "LSU child configuration");
    auto payload = value(args[0]).data();
    int n = value(args[1]).count();
    if (name == "Queue" || name == "Arbiter")
      key = name + to_string(n) + "_" + payload;
    else if (name == "BranchKillableQueue") {
      require(payload == "MemGen" && n == 8, "retry queue geometry");
      key = variant(name, 6);
    } else
      reject("unsupported LSU child " + name);
  }
  auto inst = linkCore(bind.empty() ? sc : bind, key, {});
  if (!resetOverride.empty())
    m().cls.body.back() = inst.name + ".reset := " + resetOverride;
  return inst;
}

void Run::dcache(const Tree &t, const Boundary &b, const Value &tile) {
  cache = [&](auto &fn, auto &sc, auto &args) {
    return cacheIntrinsic(m(), t, b, tile, names, fn, sc, args);
  };
  auto &p = input.p;

  Source opSource(t.rocket / "rocket/Consts.scala");
  auto commands = classBody(opSource.root, "MemoryOpConstants");
  for (size_t j = 0; j + 3 < commands.size(); ++j)
    if (commands[j].text == "def") {
      auto name = commands[j + 1].text;
      if (name.starts_with("is")) {
        auto part = commands.subspan(j);
        input.functions[name] = nextStmt(part);
      } else if (name.starts_with("M_") &&
                 commands[j + 3].text.starts_with("\"b")) {
        auto w = commands[j + 3].text;
        vars[name] = uintLit(std::stoi(w.substr(2, w.size() - 3), nullptr, 2));
      }
    }

  Module dc(p, "BoomNonBlockingDCache", "BoomNonBlockingDCache", "auto",
            "AutoBundle_10");
  module = &dc;
  auto &ports = dc.cls.ports;
  ports.replace(0, 4, program_detail::word(4));
  ports += program_detail::field("io", true) +
           parseType("BoomDCacheBundle", p.bundles).encoded;
  auto linked = LinkedTypes(p);
  for (const auto &[name, info] : p.bundles) {
    if (input.members.contains(name))
      continue;
    auto &fields = input.members[name];
    for (auto &field : linked.fields(name)) {
      fields[field.name] = field.type;
      input.order[name].push_back(field.name);
    }
  }
  auto root = factory.source.root;
  auto body = classBody(root, "BoomNonBlockingDCacheModule");
  auto &config = tile.at("dcache");
  auto &core = tile.at("core");
  b.requireLargeBoom();
  const auto &edge = b.from("dcache.node");
  auto word = core.at("xLen").asInt(), row = config.at("rowBits").asInt(),
       block = config.at("blockBytes").asInt();
  auto ways = config.at("nWays").asInt(), sets = config.at("nSets").asInt();
  require(core.at("lsuWidth").asInt() == 1 &&
              core.at("numDCacheBanks").asInt() == 1 && word == 64 &&
              ways == 8 && sets == 64 && row == 128 &&
              unsigned(row) == edge.dataBits && block == 64 &&
              config.at("replacementPolicy").asString() == "random",
          "unsupported DCache geometry");
  vars["lsuWidth"] = 1;
  vars["nWays"] = ways;
  vars["nMSHRs"] = config.at("nMSHRs").asInt();
  vars["blockOffBits"] = vars["idxLSB"] = width(block);
  vars["idxMSB"] = width(block * sets) - 1;
  vars["untagBits"] = width(block * sets);
  vars["rowOffBits"] = width(row / 8);
  vars["rowWords"] = row / word;
  vars["wordOffBits"] = vars["offsetlsb"] = width(word / 8);
  vars["wordBytes"] = word / 8;
  vars["coreDataBits"] = vars["wordBits"] = vars["xLen"] = word;
  vars["encRowBits"] = row;
  Scala hp(readSource(t.rocket / "rocket/HellaCache.scala"));
  hp.seek("def offsetlsb=wordOffBits");
  hp.seek("def lrscBackoff=");
  vars["lrscBackoff"] = number(hp.next());
  Scala cp(readSource(t.boom / "common/parameters.scala"));
  cp.seek("val lrscCycles:Int=");
  vars["lrscCycles"] = number(cp.next());
  Scala constants(readSource(t.boom / "common/consts.scala"));
  constants.seek("def NullMicroOp(implicit p:Parameters)=0.U.asTypeOf(new "
                 "boom.v4.common.MicroOp)");
  Scala replacement(readSource(t.rocket / "util/Replacement.scala"));
  replacement.seek(
      "class RandomReplacement(n_ways:Int)extends ReplacementPolicy{"
      "private val replace=Wire(Bool()) replace:=false.B def nBits=16 def "
      "perSet=false "
      "private val lfsr=LFSR(nBits,replace)");
  replacement.seek("def way=Random(n_ways,lfsr) def miss=replace:=true.B");
  // Check the LazyModule boundary before lowering the implementation body.
  Scala cacheSource(readSource(t.boom / "lsu/dcache.scala"));
  cacheSource.seek("lazy val module=new BoomNonBlockingDCacheModule(this)");
  cacheSource.seek(
      "class BoomDCacheBundle(implicit p:Parameters,edge:TLEdgeOut)extends "
      "BoomBundle()(p){"
      "val errors=new DCacheErrors val lsu=Flipped(new LSUDMemIO) }");
  cacheSource.seek(
      "implicit val edge=outer.node.edges.out(0) val "
      "(tl_out,_)=outer.node.out(0) "
      "val io=IO(new BoomDCacheBundle) io.errors:=DontCare private val "
      "fifoManagers=edge.manager.managers.filter(TLFIFOFixer.allVolatile)");
  cacheSource.seek(
      "def widthMap[T <: Data](f:Int=>T)=VecInit((0 until lsuWidth).map(f))");
  cacheSource.seek(
      "def onReset=L1Metadata(0.U,ClientMetadata.onReset) val "
      "meta=Seq.fill(lsuWidth){Module(new L1MetadataArray(onReset _))}");
  cacheSource.seek("val data=Module(if (boomParams.numDCacheBanks==1) new "
                   "BoomDuplicatedDataArray else new BoomBankedDataArray)");
  cacheSource.seek(
      "def wayMap[T <: Data](f:Int=>T)=VecInit((0 until nWays).map(f))");
  cacheSource.seek("val replacer=cacheParams.replacement");
  cacheSource.seek(
      "TLArbiter.lowest(edge,tl_out.c,wb.io.release,prober.io.rep)");
  cacheSource.seek("val loadgen=(0 until lsuWidth).map {w=>new LoadGen(");
  cacheSource.seek("val amoalu=Module(new AMOALU(xLen))");
  cacheSource.seek("amoalu.io.mask:=new "
                   "StoreGen(s3_req.uop.mem_size,s3_req.addr,0.U,xLen/8).mask");
  vars["dcacheSinglePorted"] = int(core.at("dcacheSinglePorted").asBool());
  auto inst = [&](string id, string key) {
    // AMOALU is compiled directly from Scala when the linker emits the
    // instance.
    if (key == "AMOALU") {
      m().instantiate(id, key);
      return V(V::Inst, id, "AMOALUIO");
    }
    auto ps = linked.ports(key);
    auto it = std::find_if(ps.begin(), ps.end(),
                           [](auto &field) { return field.name == "io"; });
    if (it == ps.end())
      reject("unknown module port " + key);
    m().instantiate(id, key);
    return V(V::Inst, id, it->type);
  };
  for (int i = 0; i < 3; i++)
    nextStmt(body);
  m().def("nodeOut", "Wire(TLBundle)");
  m().emit("invalidate(TLBundle, nodeOut)");
  m().assign("auto.out", "nodeOut");
  vars["io"] = hw("io", "BoomDCacheBundle");
  vars["tl_out"] = hw("nodeOut", "TLBundle");
  nextStmt(body);
  m().assign("io.errors.bus.bits", "DontCare");
  m().assign("io.errors.bus.valid", "DontCare");
  for (int i = 0; i < 3; i++)
    nextStmt(body);
  Reader st{nextStmt(body)};
  st.need("val");
  int i = 0;
  while (!st.take("Nil")) {
    auto name = st.next().text;
    vars[name] = uintLit(i++, 3);
    if (!st.take("::")) {
      st.need(":");
      st.need(":");
    }
  }
  st.need("=");
  st.need("Enum");
  require(value(st.need("(")).host() == i && i == 6, "DCache Enum");
  st.done();
  while (!body.empty()) {
    auto line = nextStmt(body);
    try {
      if (line[0].text == "def") {
        require(line.size() > 1 &&
                    (line[1].text == "onReset" || line[1].text == "wayMap"),
                "unexpected DCache method");
        continue;
      }
      if (line.size() > 1 && line[0].text == "val" &&
          line[1].text == "replacer") {
        m().def("replace", "Wire(U1)");
        m().assign("replace", uintLit(0).ref());
        inst("lfsr_prng", "MaxPeriodFibonacciLFSR");
        m().assign("lfsr_prng.io.seed.valid", uintLit(0).ref());
        vector<V> outs;
        for (int i = 0; i < 16; i++) {
          m().assign(index("lfsr_prng.io.seed.bits", i), "DontCare");
          outs.push_back(hw(index("lfsr_prng.io.out", i), "U1"));
        }
        m().assign("lfsr_prng.io.increment", "replace");
        concatenate(outs, "lfsr", "lfsr");
        continue;
      }
      if (line.size() >= 5 && line[0].text == "val" &&
          line[3].text == "Module") {
        auto key = line[1].text;
        Reader ctor{line[4].args};
        if (ctor.take("if")) {
          ctor.need("(");
          vars[key] = inst(key, "BoomDuplicatedDataArray");
          continue;
        }
        ctor.need("new");
        auto name = ctor.next().text;
        if (name == "Arbiter") {
          auto args = split(ctor.need("("));
          require(args.size() == 2 && args[0].size() >= 2 &&
                      args[0][0].text == "new",
                  "unexpected arbiter");
          auto element = args[0][1].text;
          name += to_string(value(args[1]).host()) + "_" + element;
          if (element == "TLBundleC")
            name += "_a32d128s3k4z4c";
        }
        vars[key] = inst(key, name);
        continue;
      }
      if (line.size() > 1 && line[1].text == "meta") {
        V meta(V::List);
        meta.seq.push_back(inst("meta_0", "L1MetadataArray"));
        vars["meta"] = meta;
        continue;
      }
      if (line[0].text == "TLArbiter") {
        cache("lowestC", "", {"nodeOut.c", "wb.io.release", "prober.io.rep"});
        continue;
      }
      if (line.size() > 1 && line[1].text == "loadgen") {
        auto ctor = line.back().args;
        require(!ctor.empty(), "missing LoadGen body");
        auto args = split(ctor.back().args);
        require(args.size() == 6, "LoadGen argument count");
        vars["w"] = 0;
        for (int i = 0; i < 5; ++i)
          load.push_back(value(args[i]).ref());
        load[0] = cache("loadSize", "", {load[0], load[3]});
        vars.erase("w");
        continue;
      }
      execute(line);
    } catch (const std::exception &e) {
      reject("DCache:" + to_string(line[0].line) + " " + e.what());
    }
  }
}

V Run::member(V base, const string &name, const string &sc,
              const string &bind) {
  if (base.kind == V::Inst && (base.ty == "LoadGen" || base.ty == "StoreGen")) {
    require(name == "data", "data generator accessor");
    bool load = base.ty == "LoadGen";
    Frame fieldsFrame(*this);
    vector<string> fields =
        load
            ? vector<string>{"size", "signed", "addr", "dat", "zero", "maxSize"}
            : vector<string>{"size", "addr", "dat_padded", "maxSize"};
    for (size_t i = 0; i < fields.size(); ++i)
      declare(fields[i], base.seq.at(i));
    auto &body = input.functions.at(load ? "loadData" : "storeData");
    if (!load)
      input.functions["genData"] = body;
    auto result = apply(body, {0}, sc, bind);
    if (!load)
      input.functions.erase("genData");

    return result;
  }
  if (linked) {
    if (base.ty == "Counter")
      return lookup("counterBits");
    if (base.ty == "IssueParam" && name == "iqType")
      return base.i;
    if (base.kind == V::Inst) {
      if (instanceParams.at(base.name).contains(name))
        return instanceParams.at(base.name).at(name);
      base.kind = V::Signal;
    }
    if (name == "get")
      return base;
    if (name == "last")
      return base.at(base.size() - 1);
    if (base.ty == "BoomCustomCSRs" &&
        (name == "enableOOO" || name == "enableBPD")) {
      Frame frame(*this);
      declare("custom", base);
      auto z = value(input.functions.at(name), sc, bind);
      return z;
    }
    if (!input.members.contains(base.ty) && input.p.bundles.contains(base.ty)) {
      auto &fields = input.members[base.ty];
      for (auto &field : linked->fields(base.ty))
        fields[field.name] = field.type;
    }
  }
  if (base.kind == V::Inst && name == "io")
    return hw(base.name + ".io", base.ty);
  if (base.ty == "MicroOp" && !input.members.at(base.ty).contains(name) &&
      (name == "rf_wen" || name == "is_jal" || name == "starts_bsy" ||
       name == "starts_unsafe" || name == "allocate_brtag" ||
       name == "is_sfb_br" || name == "is_sfb_shadow" || name == "is_br" ||
       name == "is_jalr")) {
    auto old = vars.extract("this");
    vars["this"] = base;
    auto body = definition(classBody(input.micro.root, "MicroOp"), name, "def");
    auto result = value(body, sc, bind);
    vars.erase("this");
    vars.insert(std::move(old));
    return result;
  }
  auto shape = input.members.find(base.ty);
  if (shape == input.members.end() || !shape->second.contains(name))
    reject("unknown member " + name + " in " + base.ty);
  return hw(base.ref() + "." + name, shape->second.at(name));
}

void Run::unpackPattern(Code pat, const V &v) {
  if (pat.size() != 1)
    reject("invalid binding");
  if (pat[0].text == "(") {
    auto elems = split(pat[0].args);
    if (int(elems.size()) != v.size())
      reject("tuple arity");
    for (size_t i = 0; i < elems.size(); ++i)
      unpackPattern(elems[i], v.at(i));
  } else
    declare(pat[0].text, v);
}

V Run::sequence(V base, Reader &r, const string &name, const string &sc,
                const string &bind) {
  V out(V::List);
  if (name == "zipWithIndex") {
    for (int i = 0; i < base.size(); ++i)
      out.seq.push_back(tuple(base.at(i), i));
    return out;
  }
  if (name == "reverse") {
    out.seq = base.values();
    std::reverse(out.seq.begin(), out.seq.end());
    return out;
  }
  if (name == "size" || name == "length")
    return base.size();
  if (name == "takeRight") {
    auto n = value(r.need("(")).count();
    for (int i = std::max(0, base.size() - n); i < base.size(); ++i)
      out.seq.push_back(base.at(i));
    return out;
  }
  if (name == "slice") {
    auto args = split(r.need("("));
    require(args.size() == 2, "slice expects start and end");
    auto start = std::max(0, value(args[0]).host());
    auto end = std::min(base.size(), value(args[1]).host());
    for (int i = start; i < end; ++i)
      out.seq.push_back(base.at(i));
    return out;
  }
  if (name == "drop") {
    auto n = value(r.need("(")).count();
    for (int i = n; i < base.size(); ++i)
      out.seq.push_back(base.at(i));
    return out;
  }
  if (name == "take") {
    auto n = std::min(value(r.need("(")).count(), base.size());
    for (int i = 0; i < n; ++i)
      out.seq.push_back(base.at(i));
    return out;
  }
  if (name == "contains") {
    auto test = value(r.need("("), sc);
    for (auto &x : base.values())
      out.seq.push_back(logic("===", x, test, sc));
    out.seq.insert(out.seq.begin(), uintLit(0));
    return reduce(out.seq, "||", sc, bind);
  }
  if (name == "reduce") {
    Reader op{r.need("(")};
    op.need("_");
    auto operation = op.next().text;
    op.need("_");
    op.done();
    return reduce(base.values(), operation, sc, r.code.empty() ? bind : "");
  }
  bool scan = name == "scanLeft" || name == "scanRight",
       fold = name == "foldLeft";
  if (!scan && !fold && name != "filter" && name != "map" && name != "foreach")
    reject("unsupported sequence method " + name);
  V state;
  if (scan || fold)
    state = value(r.need("("), sc);
  auto fn = r.is("{") ? r.need("{") : r.need("(");
  if (fn.size() == 1 && fn[0].text == "{")
    fn = fn[0].args;
  if (!fn.empty() && fn[0].text == "case")
    fn = fn.subspan(1);
  size_t arrow = find(fn, "=>");
  Code pat = fn.first(arrow);
  if (arrow < fn.size())
    fn = fn.subspan(arrow + 1);
  else
    pat = Code{};
  if (fn.empty())
    reject("empty sequence lambda");

  auto oldPrefix = prefix, oldName = returnName, oldAs = returnAs;
  int n = base.size();
  bool right = name == "scanRight";
  out.seq.resize(n + int(scan));
  if (scan)
    out.seq[right ? n : 0] = state;
  if (name == "filter")
    out.seq.clear();
  for (int j = 0; j < n; ++j) {
    Frame locals(*this);
    int i = right ? n - 1 - j : j;
    auto item = base.at(i);
    if (scan || fold)
      item = right ? tuple(item, state) : tuple(state, item);
    if (pat.empty())
      declare("_", item);
    else
      unpackPattern(pat, item);
    auto target =
        bind.empty() || !r.code.empty() || fold
            ? ""
            : bind + "_" + to_string(collectionBase + i + int(scan && !right));
    if (fold && r.code.empty() && j + 1 == n)
      target = bind;
    if (scan && !bind.empty() && r.code.size() == 3 &&
        r.code[1].text == "takeRight" && value(r.code[2].args).host() == n)
      target = bind + "_" + to_string(i);
    V v;
    if ((scan || fold) && pat.empty() && fn.size() == 3 && fn[0].text == "_" &&
        fn[2].text == "_")
      v = logic(fn[1].text, item.at(0), item.at(1), sc, target);
    else if (name == "foreach" || find(fn, "<>") < fn.size() ||
             (fn[0].text != "val" && find(fn, ":=") < fn.size()))
      block(fn);
    else if (fn[0].text == "val") {
      prefix = sc;
      returnName = fn.back().text;
      returnAs = target;
      v = block(fn, true, target);
    } else
      v = value(fn, sc, target);
    if (scan || fold)
      state = v;
    if (name == "filter") {
      if (v.host())
        out.seq.push_back(item);
    } else if (!fold)
      out.seq[i + int(scan && !right)] = v;
  }
  prefix = oldPrefix;
  returnName = oldName;
  returnAs = oldAs;
  return fold ? state : out;
}

V Run::apply(Code method, const vector<V> &args, const string &sc,
             const string &bind) {
  Reader decl{method};
  decl.need("def");
  auto name = decl.next().text;
  if (decl.is("["))
    decl.need("[");
  auto params = split(decl.need("("));
  if (params.size() != args.size())
    reject("wrong arguments to " + name);
  if (decl.is("("))
    decl.need("(");
  if (decl.take(":")) {
    decl.next();
    while (decl.take("."))
      decl.next();
  }
  if (decl.is("["))
    decl.need("[");
  decl.need("=");
  bool braces = decl.is("{");
  auto body = braces ? decl.need("{") : decl.code;
  if (body.empty())
    reject("method needs body");
  Frame locals(*this);
  auto oldPrefix = prefix, oldName = returnName, oldAs = returnAs;
  prefix = sc;
  returnName = body.back().text;
  returnAs = bind;
  for (size_t i = 0; i < params.size(); ++i)
    declare(params[i][0].text, args[i]);
  auto v = braces ? block(body, true, bind) : value(body, sc, bind);

  prefix = oldPrefix;
  returnName = oldName;
  returnAs = oldAs;
  return v;
}

V Run::make(const string &id, Code args, const string &sc, const string &bind,
            bool reverse) {
  auto parts = split(args);
  vector<V> values;
  for (auto code : parts)
    values.push_back(
        value(code.size() > 2 && code[0].text == "init" && code[1].text == "="
                  ? code.subspan(2)
                  : code,
              sc));
  auto arg = [&](size_t n) -> const V & {
    if (n != values.size())
      reject("wrong arity for " + id);
    return values.at(0);
  };
  if (instantiateSource) {
    if (id == "Some")
      return arg(1);
    if (id == "recode" || id == "box" || id == "unbox" || id == "sanitizeNaN") {
      auto x = arg(id == "unbox" ? 3 : 2).ref();
      auto tag = id == "sanitizeNaN" ? "" : values[1].ref();
      auto fmt = id == "box" || id == "recode" ? "" : values.back().name;
      require(fmt.empty() || fmt == "D" || fmt == "S", "unsupported FP format");
      return hw(
          emitCoreFloat(m(), *tree, *coreValue, names, sc, id, x, tag, fmt),
          id == "unbox" && fmt == "S" ? "U33" : "U65");
    }
    if (id == "Pipe") {
      auto valid = arg(3).ref(), data = values[1].ref();
      auto ty = values[1].ty;
      auto name = sc;
      auto stages = values[2].count();
      require(stages > 0 && stages < 64, "unsupported Pipe length");
      for (int i = 0; i < stages; ++i) {
        name += "_pipe";
        m().def(name + "_v", "RegInit(U1, clock, reset, 0.U(1.W))");
        m().assign(name + "_v", valid);
        m().def(name + "_b", "Reg(" + ty + ", clock)");
        m().emit("when (" + valid + ") {");
        m().assign(name + "_b", data);
        m().emit("}");
        valid = name + "_v";
        data = name + "_b";
      }
      name = bind.empty() ? name + "_out" : bind;
      m().def(name, "Wire(Valid_" + ty + ")");
      m().assign(name + ".valid", valid);
      m().assign(name + ".bits", data);
      return hw(name, "Valid_" + ty);
    }
  }
  if (instantiateSource && id == "ieee")
    return hw(emitCoreIeee(m(), *tree, *coreValue, sc, arg(1).ref()), "U64");
  if (linked) {
    if (id == "Some")
      return arg(1);
    if (id == "ieee")
      return hw(emitCoreIeee(m(), *tree, *coreValue, sc, arg(1).ref()), "U64");
    if (id == "GetNewBrMask" && values.at(1).ty != "MicroOp")
      return apply(input.functions.at("maskUInt"), values, sc, bind);
    if (id == "UpdateBrMask") {
      auto i = values.size() == 3 ? 2 : values.at(1).ty == "MicroOp" ? 0 : 1;
      return apply(input.functions.at("updateMask" + to_string(i)), values, sc,
                   bind);
    }
    if (id == "IsKilledByBranch") {
      auto &x = values.at(2);
      if (x.ty != "MicroOp" && !x.ty.starts_with("U"))
        x = member(x, "uop", sc, "");
      if (x.ty.starts_with("U"))
        return apply(input.functions.at("apply"), values, sc, bind);
    }
    if (id == "IssueUnit") {
      auto iq = values.at(0).i;
      auto key = iq == integer("IQ_MEM")   ? "IssueUnitCollapsing_Variant2"
                 : iq == integer("IQ_UNQ") ? "IssueUnitCollapsing_Variant3"
                                           : "IssueUnitBanked";
      return linkCore(bind, key, {});
    }
  }
  if (id == "chiselTypeOf")
    return data(arg(1).ty);
  if (id == "MuxCase") {
    auto v = arg(2);
    for (int j = values[1].size() - 1; j >= 0; --j) {
      auto row = values[1].at(j);
      v = mux(row.at(0), row.at(1), v, sc, j ? "" : bind);
    }
    return v;
  }
  if (id == "List" || id == "Seq" || id == "Array") {
    V v(V::List);
    v.seq = std::move(values);
    return v;
  }
  if (id == "GetRd" || id == "GetRs1") {
    auto old = vars.extract("inst");
    vars["inst"] = arg(1);
    auto v = value(definition(classBody(input.constants.root, "RISCVConstants"),
                              id, "def"),
                   sc, bind);
    vars.erase("inst");
    vars.insert(std::move(old));
    return v;
  }
  if (id == "ShiftRegister") {
    auto z = arg(2);
    for (int i = 0; i < values[1].count(); ++i) {
      auto key = fresh(join(sc, "r"));
      m().def(key, "Reg(" + z.ty + ", clock)");
      m().emit("when (" + literal(1) + ") {");
      m().assign(key, z.ref());
      m().emit("}");
      z = hw(key, z.ty);
    }
    return z;
  }
  if (id == "Range") {
    arg(2);
    return logic("until", values[0], values[1], sc, bind);
  }
  if (id == "PriorityMux" && values.size() == 1) {
    auto &rows = arg(1);
    require(rows.size() > 0, "empty priority selector");
    auto z = rows.at(rows.size() - 1).at(1);
    for (int j = rows.size() - 2; j >= 0; --j) {
      auto row = rows.at(j);
      z = mux(row.at(0), row.at(1), z, sc, j ? "" : bind);
    }
    return z;
  }
  if (id == "PriorityMux" || id == "PriorityEncoder") {
    auto select = unpack(arg(id == "PriorityMux" ? 2 : 1), sc);
    vector<V> data;
    if (id == "PriorityMux")
      data = values[1].values();
    else
      for (size_t i = 0; i < select.size(); ++i)
        data.push_back(uintLit(i));
    require(!data.empty() && select.size() == data.size(),
            "bad priority mux arguments");
    auto z = data.back();
    for (int i = int(data.size()) - 2; i >= 0; --i)
      z = mux(select[i], data[i], z, sc, i ? "" : bind);
    return z;
  }
  if (id == "SyncReadMem" || id == "Mem") {
    int n = arg(2).count();
    require(n > 0 && !bind.empty(), "missing memory name or depth");
    auto key = fresh(bind);
    auto type = values[1].data();
    m().def(key, id + "(" + to_string(n) + ", " + type + ")");
    V memory(V::Memory, key, type);
    memory.i = n;
    return memory;
  }
  if (id == "bankAlign" || id == "bank") {
    auto prev = vars.extract("addr");
    vars["addr"] = arg(1);
    auto v = value(input.functions.at(id), sc, bind);
    vars.erase("addr");
    vars.insert(std::move(prev));
    return v;
  }
  if (input.functions.contains(id))
    return apply(input.functions.at(id), values, sc, bind);
  if (id == "BypassAllocations")
    return apply(bypass, values, sc, bind);
  if (id == "log2Ceil" || id == "log2Up")
    return width(arg(1).count());
  if (id == "isPow2")
    return int(std::has_single_bit(unsigned(arg(1).count())));
  if (id == "WireDefault" || id == "Wire" || id == "WireInit" || id == "Reg" ||
      id == "RegInit" || id == "RegNext" || id == "RegEnable") {
    bool wire = id.starts_with("Wire");
    bool init = id == "WireDefault" || id == "RegInit" || id == "WireInit";
    bool next = id == "RegNext", enable = id == "RegEnable";
    bool initNext = next && parts.size() == 2;
    if (initNext)
      init = true;
    bool specify = id == "RegInit" && parts.size() == 2;
    auto &first = arg(enable || specify || initNext ? 2 : 1);
    string t =
        (specify || (!init && !next && !enable)) ? first.data() : first.ty;
    if ((next || ((id == "WireDefault" || id == "WireInit") &&
                  first.name.find(".U(") == string::npos)) &&
        t != "U1" && t.starts_with("U"))
      t = "U";
    if (t.empty())
      reject("unknown type in " + id);
    auto key =
        fresh(!bind.empty()               ? bind
              : rocketCacheImpl && enable ? join(sc, "r")
              : isLsu() && wire ? sc.empty() ? "_WIRE" : "_" + sc + "_WIRE"
                                : join(sc, wire ? "WIRE" : "REG"));
    if (key == "debug_sc_fail_addr")
      t = "U";
    if (isLsu() && next && first.vectorType() &&
        inferredWidths.contains(first.name))
      t = vecOf(first.size(), "U");
    if (wire)
      m().def(key, "Wire(" + t + ")");
    else if (init)
      m().def(key,
              "RegInit(" + t + ", clock, reset, " + values.back().ref() + ")");
    else
      m().def(key, "Reg(" +
                       (key == "s2_tag_match_way" ? string("Vec(1, U)") : t) +
                       ", clock)");
    auto result = hw(key, (next || id == "WireInit") ? first.ty : t);
    if (t == "U")
      inferredWidths.insert(key);
    if (next && m().cls.base == "BoomNonBlockingDCache")
      m().assign(key, first.ref());
    else if ((wire && init) || next)
      connect(result, first);
    if (enable) {
      m().emit("when (" + values[1].ref() + ") {");
      m().assign(key, first.ref());
      m().emit("}");
    }
    return result;
  }
  if (id == "VecInit") {
    auto elements = arg(1).values();
    if (elements.empty())
      reject("empty VecInit");
    auto t = vecOf(elements.size(), elements.front().ty);
    auto key = fresh(!bind.empty() ? bind
                     : sc.empty()  ? "_WIRE"
                                   : "_" + sc + "_WIRE");
    m().def(key, "Wire(" + t + ")");
    for (size_t i = 0; i < elements.size(); ++i)
      m().assign(index(key, i), elements[i].ref());
    return hw(key, t);
  }
  if (id == "Fill") {
    auto n = arg(2).count();
    if (n > 2 && std::has_single_bit(unsigned(n)) && values[1].width() != 1) {
      auto v = values[1];
      for (; n > 1; n /= 2)
        v = node(sc, "cat(" + v.ref() + ", " + v.ref() + ")",
                 n == 2 ? bind : "", bits(2 * v.width()));
      return v;
    }
    if (n == 2 && values[1].width() != 1)
      return node(sc, "cat(" + values[1].ref() + ", " + values[1].ref() + ")",
                  bind, bits(2 * values[1].width()));
    if (values[1].width() != 1)
      reject("only Bool Fill supported");
    return mux(values[1], maskLit(n), uintLit(0, n), sc, bind);
  }
  if (id == "L1Metadata") {
    arg(2);
    auto key = fresh(sc + "_meta");
    m().def(key, "Wire(L1Metadata)");
    m().assign(key + ".tag", values[0].ref());
    m().assign(key + ".coh", values[1].ref());
    return hw(key, "L1Metadata");
  }
  if (id == "Mux") {
    arg(3);
    return mux(values[0], values[1], values[2], sc, bind);
  }
  if (id == "Mux1H") {
    if (values.size() == 1) {
      vector<V> controls, data;
      for (auto row : values[0].values()) {
        controls.push_back(row.at(0));
        data.push_back(row.at(1));
      }
      return muxOne(controls, data, sc, bind);
    }
    arg(2);
    return muxOne(unpack(values[0], sc), values[1].values(), sc,
                  linked ? bind : "");
  }
  if (id == "UIntToOH") {
    auto &x = arg(1);
    if (x.width() > 12)
      reject("oversized one-hot conversion");
    return node(sc, "dshl(" + literal(1) + ", " + x.ref() + ")", bind,
                bits(1 << x.width()));
  }
  if (id == "PriorityEncoderOH")
    return priority(arg(1), sc, bind, reverse);
  if (id == "OHToUInt")
    return encode(arg(1), sc, bind);
  if (id == "PopCount") {
    auto xs = unpack(arg(1), sc);
    vector<Val> controls;
    for (auto &x : xs)
      controls.push_back(sig(x.ref()));
    return hw(popcount(sc, controls,
                       factory.filename.starts_with("issue-") ? bind : "")
                  .name,
              bits(width(xs.size() + 1)));
  }
  if (id == "Cat") {
    std::reverse(values.begin(), values.end());
    return concatenate(values, sc, bind);
  }
  reject("unknown rename function " + id);
}

V Run::value(Code c, const string &sc, const string &bind) {
  if (rocketCacheImpl)
    if (auto result = cacheExpression(c, sc, bind))
      return *result;
  if (instantiateSource && c.size() == 3 && c[0].text == "(" &&
      c[1].text == "." && c[2].text == "asBool") {
    auto v = value(c[0].args, sc, bind);
    require(v.ty == "U1", "expected one-bit asBool");
    return v;
  }
  if (instantiateSource && c.size() == 4 && c[0].text == "Cat" &&
      c[2].text == "." && c[3].text == "asUInt")
    return value(c.first(2), sc, bind);
  Reader r{c};
  if (r.is("-") && r.code.size() == 4 && r.code[3].text == "S") {
    r.need("-");
    auto n = number(r.next().text);
    r.need(".");
    r.need("S");
    r.done();
    int w = 1 + std::bit_width(unsigned(std::max(1, n) - 1));
    return hw("(-" + to_string(n) + ").S(" + to_string(w) + ".W)",
              "S" + to_string(w));
  }
  if (r.take("-")) {
    if (r.code.size() != 1)
      reject("negative integer");
    return -number(r.next().text);
  }
  if (r.take("BitPat")) {
    if (r.take(".")) {
      r.need("dontCare");
      auto n = value(r.need("(")).count();
      r.done();
      return V(V::Pattern, string(n, '?'));
    }
    Reader p{r.need("(")};
    auto pat = p.next().text;
    p.done();
    r.done();
    if (!pat.starts_with("\"b") || !pat.ends_with('"'))
      reject("invalid BitPat");
    return V(V::Pattern, pat.substr(2, pat.size() - 3));
  }
  if (r.take("withReset")) {
    auto old = resetOverride;
    resetOverride = value(r.need("(")).ref();
    auto body = r.need("{");
    r.done();
    auto result = value(body, sc, bind);
    resetOverride = old;
    return result;
  }
  if (isLsu() && c.size() >= 3 && c[c.size() - 2].text == "suggestName" &&
      c[c.size() - 3].text == ".") {
    Reader arg{c.back().args};
    auto name = arg.next().text;
    arg.done();
    require(name.size() >= 2 && name.starts_with('"') && name.ends_with('"'),
            "suggestName string");
    return value(c.first(c.size() - 3), sc, name.substr(1, name.size() - 2));
  }
  if (isLsu() && c.size() > 1 && c[0].text == "new" &&
      c[1].text == "freechips") {
    for (string word :
         {"new", "freechips", ".", "rocketchip", ".", "rocket", "."})
      r.need(word);
    auto cls = r.next().text;
    bool load = cls == "LoadGen";
    require(load || cls == "StoreGen", "LSU data generator");
    auto args = split(r.need("("));
    r.done();
    require(args.size() == (load ? 6 : 4), "data generator arity");
    auto scope = bind.empty() ? sc : "";
    V out(V::Inst, cls, cls);
    for (auto expr : args)
      out.seq.push_back(value(expr, scope));
    int bytes = out.seq.back().count();
    require(bytes == 8, "data generator width");
    auto &data = out.seq[load ? 3 : 2];
    auto &size = out.seq.front();
    auto key = fresh(join(scope, "size"));
    auto type = bits(width(width(bytes) + 1));
    m().def(key, "Wire(" + type + ")");
    m().assign(key, size.ref());
    size = hw(key, type);
    if (data.width() < bytes * 8)
      data =
          node(scope, "pad(" + data.ref() + ", " + to_string(bytes * 8) + ")",
               "", bits(bytes * 8));
    return out;
  }
  if (isLsu() && r.take("rocket")) {
    r.need(".");
    return value(r.code, sc, bind);
  }
  if (r.take("coreParams")) {
    r.need(".");
    auto result = lookup(r.next().text);
    r.need(".");
    r.need("W");
    r.done();
    return result;
  }
  if (linked) {
    if (r.take("boom")) {
      r.need(".");
      r.need("v4");
      r.need(".");
      r.need("util");
      r.need(".");
      return value(r.code, sc, bind);
    }
    if (r.take("random")) {
      r.need(".");
      r.need("LFSR");
      int n = value(r.need("(")).count();
      r.done();
      require(n == 7, "unlinked LFSR width");
      auto id = fresh(join(sc, "prng"));
      m().instantiate(id, "MaxPeriodFibonacciLFSR_Variant3");
      m().assign(id + ".io.seed.valid", literal(0));
      for (int i = 0; i < n; ++i)
        m().assign(index(id + ".io.seed.bits", i), "DontCare");
      m().assign(id + ".io.increment", literal(1));
      return concatenate(hw(id + ".io.out", vecOf(n, "U1")).values(), sc, bind);
    }
    if (r.take("perfEvents")) {
      r.need(".");
      r.need("evaluate");
      auto sel = value(r.need("("));
      r.done();
      return eventCheck(sel, sc);
    }
    if (c.size() == 2 && r.take("getOrElse")) {
      auto args = split(r.need("("));
      r.done();
      auto which = args.at(0).front().text;
      int i = which == "enableOOOCSR"   ? 0
              : which == "enableBPDCSR" ? 1
              : which == "chickenCSR"   ? 2
                                        : -1;
      require(i >= 0, "unknown custom CSR");
      declare("_", member(lookup("custom"), "csrs", "", "").at(i));
      return value(args.at(1), sc, bind);
    }
    if (r.take("PlusArg")) {
      auto args = split(r.need("("));
      r.done();
      require(args.size() == 3 &&
                  args.at(0).front().text == "\"boom_timeout\"" &&
                  value(args[1]).host() == 13,
              "unknown plusarg");
      auto key = fresh("plusarg_reader");
      m().def(key, "Module(plusarg_reader)");
      return hw(key + ".out", "U5");
    }
    if (r.is("CSR") && r.code.size() > 2 && r.code[2].text == "maskCmd") {
      r.need("CSR");
      r.need(".");
      return value(r.code, sc, bind);
    }
  }
  if (!instantiateSource && r.take("tile")) {
    r.need(".");
    r.need("FPConstants");
    r.need(".");
    r.need("FLAGS_SZ");
    r.need(".");
    r.need("W");
    r.done();
    return lookup("FLAGS_SZ");
  }
  if (r.take("FlushTypes")) {
    r.need(".");
    auto method = r.next().text;
    if (r.code.empty())
      return lookup(method);
    auto args = r.need("(");
    r.done();
    return make(method, args, sc, bind);
  }
  if (r.is("this") && r.code.size() > 1 && r.code[1].text == ".")
    return value(r.code.subspan(2), sc, bind);
  if (r.take("freechips")) {
    r.need(".");
    r.need("rocketchip");
    r.need(".");
    if (r.take("tile")) {
      r.need(".");
      r.need("FPConstants");
      r.need(".");
      if (r.take("RM_SZ")) {
        r.need(".");
        r.need("W");
        r.done();
        return lookup("RM_SZ");
      }
      r.need("FLAGS_SZ");
      r.need(".");
      r.need("W");
      r.done();
      return lookup("FLAGS_SZ");
    }
    r.need("rocket");
    r.need(".");
    auto cls = r.next().text;
    if (cls == "CSR" && r.code.size() == 2) {
      r.need(".");
      return lookup("CSR_" + r.next().text);
    }
    if (cls == "Causes") {
      r.need(".");
      r.need("all");
      r.need(".");
      r.need("max");
      r.need("+");
      return integer("maxCause") + value(r.code).count();
    }
    r.need(".");
    if (cls == "M_SZ") {
      r.need("W");
      r.done();
      return lookup(cls);
    }
    auto field = r.next().text;
    r.need(".");
    r.need("W");
    r.done();
    return lookup(cls + "_" + field);
  }
  if (r.take("if")) {
    bool cond = value(r.need("(")).host();
    auto alt = find(r.code, "else");
    if (alt == r.code.size())
      reject("if expression needs else");
    auto arm = cond ? r.code.first(alt) : r.code.subspan(alt + 1);
    if (!arm.empty() && arm[0].text == "return")
      arm = arm.subspan(1);
    if (arm.size() == 1 && arm[0].text == "{") {
      auto saved = prefix;
      prefix = sc;
      auto z = block(arm[0].args, true, bind);
      prefix = saved;
      return z;
    }
    return value(arm, sc, bind);
  }
  if (isLsu() || instantiateSource)
    for (size_t j = 1; j + 1 < c.size(); ++j)
      if (c[j].text == "->" || (c[j].text == "-" && c[j + 1].text == ">")) {
        auto a = value(c.first(j), sc);
        auto b = value(c.subspan(j + (c[j].text == "->" ? 1 : 2)), sc);
        return tuple(a, b);
      }
  static const std::map<string, int> prec = {
      {"^", 2},   {"max", 1}, {"++", 1}, {"zip", 1}, {"until", 1}, {"||", 2},
      {"|", 2},   {"&&", 3},  {"&", 3},  {"==", 4},  {"!=", 4},    {"===", 4},
      {"=/=", 4}, {"<<", 5},  {"<", 5},  {"<=", 5},  {">", 5},     {">=", 5},
      {">>", 5},  {"+", 6},   {"-", 6},  {"*", 7},   {"/", 7},     {"%", 7}};
  size_t pos = 0;
  int best = 100;
  for (size_t i = 1; i < c.size(); ++i) {
    auto it = prec.find(c[i].text);
    if (it != prec.end() && it->second <= best) {
      best = it->second;
      pos = i;
    }
  }
  auto mapPos = find(c, "map");
  if (pos && c[pos].text == "zip" && mapPos > pos && mapPos < c.size()) {
    auto zipped = value(c.first(mapPos), sc);
    Reader after{c.subspan(mapPos + 1)};
    auto result = sequence(zipped, after, "map", sc, bind);
    if (after.take("reduce"))
      result = sequence(result, after, "reduce", sc, bind);
    after.done();
    return result;
  }
  if (pos) {
    bool namedConcat = factory.filename.starts_with("issue-") &&
                       c[pos].text == "++" && !bind.empty();
    auto a = value(c.first(pos), sc,
                   namedConcat || (isLsu() && c[pos].text == "++") ? bind : "");
    auto start = collectionBase;
    if (namedConcat)
      collectionBase += a.size();
    auto b = value(c.subspan(pos + 1), sc, namedConcat ? bind : "");
    collectionBase = start;
    if (c[pos].text == "++") {
      auto v = V(V::List);
      v.seq = a.values();
      for (auto &x : b.values())
        v.seq.push_back(x);
      return v;
    }
    if (c[pos].text == "zip") {
      V result(V::List);
      for (int i = 0; i < std::min(a.size(), b.size()); ++i)
        result.seq.push_back(tuple(a.at(i), b.at(i)));
      return result;
    }
    return logic(c[pos].text, a, b, sc, bind);
  }
  if (r.take("!")) {
    auto x = value(r.code, sc);
    if (x.kind == V::Int)
      return int(!x.i);
    return node(sc, "eq(" + x.ref() + ", " + literal(0) + ")", bind);
  }
  if (r.take("~")) {
    auto x = value(r.code, sc);
    return node(sc, "not(" + x.ref() + ")", bind, x.ty);
  }
  if (r.is("Decoupled") || r.is("new") || r.is("UInt") || r.is("Bool") ||
      r.is("Vec") || r.is("Valid") || r.is("Bits")) {
    bool flip = false;
    return data(kind(c, flip));
  }
  auto &first = r.next();
  const auto &id = first.text;
  V v;
  if (id == "outer") {
    r.need(".");
    auto key = r.next().text;
    r.need(".");
    if (key == "icacheParams") {
      r.need("fetchBytes");
      v = lookup("fetchBytes");
    } else {
      require(key == "icache", "unsupported outer reference");
      r.need("module");
      v = V(V::Inst, key, "ICache_IO");
    }
  } else if (id == "None" && vars.contains(id))
    v = lookup(id);
  else if (id == "Nil" || id == "None")
    v = V(V::List);
  else if ((id == "Array" || id == "Seq") && r.take(".")) {
    r.need("fill");
    auto n = value(r.need("(")).count();
    auto expr = r.is("{") ? r.need("{") : r.need("(");
    v = V(V::List);
    for (int i = 0; i < n; ++i)
      v.seq.push_back(value(
          expr, sc,
          id == "Array" && factory.filename.starts_with("issue-") ? "_WIRE"
          : bind.empty() ? ""
                         : bind + "_" + to_string(i)));
  } else if (coreValue && id == "p" && r.is("(")) {
    Reader key{r.need("(")};
    key.need("tile");
    key.need(".");
    key.need("TileKey");
    key.done();
    r.need(".");
    r.need("core");
    r.need(".");
    r.need("fpu");
    auto &fpu = coreValue->at("fpu");
    if (r.take(".")) {
      r.need("get");
      r.need(".");
      v = fpu.at(r.next().text).asInt();
    } else
      v = int(fpu.type != "None");
  } else if (instantiateSource && id == "tile") {
    r.need(".");
    r.need("FType");
    r.need(".");
    v = V(V::Data, r.next().text);
  } else if (id == "ArrayBuffer") {
    r.need("[");
    Reader{r.need("(")}.done();
    v = V(V::List);
  } else if (id == "MuxLookup") {
    auto args = split(r.need("("));
    auto key = value(args.at(0), sc);
    v = value(args.at(1), sc);
    auto rows = value(r.need("("), sc);
    for (int j = 0; j < rows.size(); ++j) {
      auto row = rows.at(j);
      v = mux(logic("===", row.at(0), key, sc), row.at(1), v, sc,
              j + 1 == rows.size() ? bind : "");
    }
  } else if (id == "(") {
    Code part = first.args;
    if (find(part, ",") < part.size()) {
      v = V(V::List);
      for (auto expr : split(part))
        v.seq.push_back(value(expr, sc));
    } else
      v = value(part, sc, r.code.empty() ? bind : "");
  } else if (id == "{") {
    auto old = prefix;
    if (isLsu())
      prefix = sc;
    v = block(first.args, true, bind);
    prefix = old;
  } else if (cache && id == "loadgen") {
    require(value(r.need("(")).host() == 0, "single loadgen");
    r.need(".");
    r.need("data");
    v = hw(cache("loadData", sc, load), "U64");
  } else if (cache && id == "edge") {
    r.need(".");
    r.need("done");
    auto src = value(r.need("(")).ref();
    v = hw(cache(src.ends_with(".c") ? "doneC" : "doneA", sc, {src}), "U1");
  } else if (cache && id == "cfg") {
    r.need(".");
    r.need("nMSHRs");
    v = lookup("nMSHRs");
  } else if (cache && id == "replacer") {
    r.need(".");
    r.need("way");
    v = extract(hw("lfsr", "U16"), 2, 0, sc, bind);
  } else if (id == "widthMap" || id == "wayMap") {
    auto body = r.need("(");
    auto n = integer(id == "widthMap" ? "lsuWidth" : "nWays");
    auto arrow = find(body, "=>");
    require(arrow == 1 && body.size() > 2 && n > 0 && n <= 64,
            "invalid map body");
    require(body.front().text != "(" || !body.front().args.empty(),
            "missing lambda parameter");
    auto key = body.front().text == "(" ? body.front().args[0].text
                                        : body.front().text;
    auto old = vars.extract(key);
    vector<V> vals;
    for (int j = 0; j < n; ++j) {
      vars[key] = j;
      vals.push_back(value(body.subspan(arrow + 1), sc));
    }
    vars.erase(key);
    vars.insert(std::move(old));
    auto t = vecOf(n, vals[0].ty);
    auto tag = fresh(!bind.empty() ? bind
                     : sc.empty() || sc.starts_with("dataReadArb")
                         ? "_WIRE"
                         : "_" + sc + "_WIRE");
    bool inferred = tag == "s1_tag_match_way" ||
                    (isLsu() && inferredWidths.contains(vals[0].name));
    if (inferred)
      inferredWidths.insert(tag);
    m().def(tag, "Wire(" + (inferred ? vecOf(n, "U") : t) + ")");
    for (int j = 0; j < n; j++)
      m().assign(index(tag, j), vals[j].ref());
    v = hw(tag, t);
  } else if (id == "NullMicroOp" && input.functions.contains(id)) {
    r.take("(");
    v = apply(input.functions.at(id), {}, sc, bind);
  } else if (id == "NullMicroOp") {
    auto key = fresh("_" + sc + "_WIRE");
    m().def(key, "Wire(MicroOp)");
    auto zero = [&](auto &self, const string &path, const string &t) -> void {
      auto x = hw(path, t);
      if (x.vectorType()) {
        for (int i = 0; i < x.size(); ++i)
          self(self, index(path, i), x.element());
      } else if (input.order.contains(t)) {
        auto &order = input.order.at(t);
        for (auto it = order.rbegin(); it != order.rend(); ++it)
          self(self, path + "." + *it, input.members.at(t).at(*it));
      } else
        m().assign(path, uintLit(0, x.width()).name);
    };
    zero(zero, key, "MicroOp");
    v = hw(key, "MicroOp");
  } else if (id == "true" || id == "false")
    v = int(id == "true");
  else if (id == "CSR" || id == "Causes" || id == "FPConstants") {
    r.need(".");
    v = lookup(id + "_" + r.next().text);
  } else if (id.starts_with("\"b") && id.ends_with('"')) {
    int x = 0;
    if (id.size() > 33)
      reject("binary constant too wide");
    for (char c : id.substr(2, id.size() - 3)) {
      if (c != '0' && c != '1')
        reject("bad UInt constant");
      x = 2 * x + c - '0';
    }
    r.need(".");
    r.need("U");
    v = uintLit(x);
  } else if (id == "'") {
    auto x = r.next().text;
    if (x.size() != 1)
      reject("char literal");
    r.need("'");
    v = int(x[0]);
  } else if (id.size() == 3 && id[0] == '\'' && id[2] == '\'')
    v = int(id[1]);
  else if (id == "DontCare")
    v = hw(id, "");
  else if (!id.empty() && std::isdigit(static_cast<unsigned char>(id.front())))
    v = number(id);
  else if (id == "Module") {
    Reader ctor{r.need("(")};
    if (instantiateSource)
      return instantiateSource(ctor, bind);
    if (isLsu()) {
      r.done();
      return lsuInstance(ctor, sc, bind);
    }
    if (linked)
      return coreInstance(ctor, r, sc, bind);
    if (!frontModules.empty())
      return frontInstance(ctor, bind);
    if (ctor.take("if")) {
      bool cond = value(ctor.need("(")).host();
      auto a = ctor.need("{");
      ctor.need("else");
      auto b = ctor.need("{");
      ctor.done();
      ctor = {cond ? a : b};
    }
    ctor.need("new");
    auto family = ctor.next().text;
    vector<V> params;
    for (auto arg : split(ctor.need("(")))
      params.push_back(value(arg));
    ctor.done();
    if (family == "RegisterReadDecode") {
      auto key = variant(family, params.at(0).count());
      auto instance = fresh(bind);
      m().instantiate(instance, key);
      return V(V::Inst, instance, "RRdPorts");
    }
    auto key = input.build(family, params);
    if (module)
      m().instantiate(bind, key);
    v = V(V::Inst, bind, key + "_RenamePorts");
  } else if (vars.contains("this") && lookup("this").ty == "MicroOp" &&
             input.members.at("MicroOp").contains(id))
    v = member(lookup("this"), id, sc, r.code.empty() ? bind : "");
  else if (vars.contains(id))
    v = lookup(id);
  else if (input.functions.contains(id) && !r.is("(")) {
    auto expr = input.functions.at(id);
    require(expr.size() > 3 && expr[2].text == "=",
            "invalid parameterless method " + id);
    v = value(expr.subspan(3), sc, bind);
  } else if (vars.contains("this") && !r.is("("))
    v = member(lookup("this"), id, sc, r.code.empty() ? bind : "");
  else {
    if (!r.is("("))
      reject("unknown expression " + id);
    auto args = r.need("(");
    bool reverse = false;
    if (id == "PriorityEncoderOH" && r.take(".")) {
      r.need("reverse");
      reverse = true;
    }
    v = make(id, args, sc, r.code.empty() ? bind : "", reverse);
  }
  while (!r.code.empty()) {
    if (r.is("(")) {
      auto parts = split(r.need("("));
      if (parts.empty() || parts.size() > 2)
        reject("bad subscript");
      auto final = (r.code.empty() ||
                    (r.code.size() == 2 && r.code[0].text == "." &&
                     r.code[1].text == "asUInt" && v.ty.starts_with("U")))
                       ? bind
                       : "";
      auto i = value(parts[0], sc);
      if (v.kind == V::Memory) {
        require(parts.size() == 1, "memory port argument count");
        if (i.width() > width(v.i))
          i = extract(i, width(v.i) - 1, 0, sc);
        auto port = fresh(join(sc, "MPORT"));
        m().def(port, "memPort(" + v.name + ", infer, " + i.ref() + ", clock)");
        v = hw(port, v.ty);
      } else if (parts.size() == 2) {
        auto j = value(parts[1], sc);
        v = extract(v, i.count(), j.count(), sc, final);
      } else if (linked && i.kind == V::Int && input.p.bundles.contains(v.ty)) {
        v = member(v, to_string(i.i), sc, "");
      } else if (v.kind == V::List || v.vectorType()) {
        if (i.kind == V::Int)
          v = v.at(i.i);
        else {
          int idxWidth = width(v.size());
          if (inferredWidths.contains(i.name)) {
            auto padded = logic("|", i, uintLit(0, idxWidth), sc);
            i = extract(padded, idxWidth - 1, 0, sc);
          } else if (i.width() > idxWidth)
            i = extract(i, idxWidth - 1, 0, sc);
          v = hw(v.ref() + "[" + i.ref() + "]", v.element());
        }
      } else if (i.kind == V::Int)
        v = extract(v, i.count(), i.count(), sc, final);
      else {
        auto shifted =
            node(sc, "dshr(" + v.ref() + ", " + i.ref() + ")", "", v.ty);
        v = extract(shifted, 0, 0, sc, final);
      }
      continue;
    }
    if (!r.is("map") && !r.is("reduce") && !r.is("foreach"))
      r.need(".");
    auto method = r.next().text;
    if (method == "asInstanceOf") {
      Reader type{r.need("[")};
      type.need(v.ty);
      type.done();
      continue;
    }
    auto final = (r.code.empty() ||
                  (r.code.size() == 2 && r.code[0].text == "." &&
                   r.code[1].text == "asUInt" && v.ty.starts_with("U")))
                     ? bind
                     : "";
    if (method == "extract") {
      auto args = split(r.need("("));
      require(args.size() == 2, "extract arguments");
      auto hi = value(args[0]).count(), lo = value(args[1]).count();
      v = extract(v, hi, lo, sc, r.code.empty() ? bind : "");
    } else if (instantiateSource && vars.contains(v.name + "." + method)) {
      v = lookup(v.name + "." + method);
    } else if (method == "withFilter" || method == "count") {
      v = sequence(v, r, "filter", sc, bind);
      if (method == "count")
        v = v.size();
    } else if (instantiateSource && method == "viewAsSupertype") {
      Reader arg{r.need("(")};
      arg.need("new");
      arg.need("tile");
      arg.need(".");
      v.ty = arg.next().text;
      arg.done();
    } else if (instantiateSource && method == "t" && v.kind == V::Inst) {
      v = lookup(v.name + ".t");
    } else if (method == "fu_code_is" && v.ty == "MicroOp") {
      auto arg = value(r.need("("), sc);
      Frame frame(*this);
      declare("this", v);
      auto code = classBody(input.micro.root, "MicroOp");
      for (size_t i = 0; i + 4 < code.size(); ++i)
        if (code[i].text == "def" && code[i + 1].text == method) {
          auto body = code.subspan(i);
          v = apply(nextStmt(body), {arg}, sc, bind);
          break;
        }
      require(v.ty == "U1", "missing MicroOp.fu_code_is");
    } else if (method == "indexWhere") {
      Reader arg{r.need("{")};
      auto x = arg.next().text;
      arg.need(":");
      arg.need("Bool");
      arg.need("=>");
      arg.need(x);
      arg.done();
      int n = v.size();
      auto z = uintLit(n - 1);
      for (int i = n - 2; i >= 0; --i)
        z = mux(v.at(i), uintLit(i), z, sc, i ? "" : bind);
      v = z;
    } else if (method == "onAccess") {
      auto cmd = value(r.need("("), sc);
      r.need(".");
      auto field = r.next().text;
      require(cache && (field == "_1" || field == "_3"),
              "unsupported access result");
      v = hw(cache(field == "_1" ? "onAccess1" : "onAccess3", sc,
                   {v.ref(), cmd.ref()}),
             field == "_1" ? "U1" : "ClientMetadata");
    } else if (method == "isValid" && v.ty == "ClientMetadata") {
      r.need("(");
      v = node(sc, "gt(" + v.name + ".state, 0.U(2.W))", final);
    } else if (method == "toSeq") {
      auto vs = v.values();
      v = V(V::List);
      v.seq = std::move(vs);
    } else if (method == "fire") {
      v = logic("&&", member(v, "ready", sc, ""), member(v, "valid", sc, ""),
                sc, final);
    } else if (method == "asTypeOf") {
      auto type = value(r.need("(")).data();
      if (!input.order.contains(type))
        reject("unsupported asTypeOf");
      auto key = fresh(!bind.empty() && r.code.empty() ? bind
                       : sc.empty()                    ? "_WIRE"
                                                       : "_" + sc + "_WIRE");
      m().def(key, "Wire(" + type + ")");
      bool constant = v.ref() == uintLit(0).name;
      int offset = 0;
      if (!constant) {
        auto name = fresh("_" + sc + "_WIRE");
        m().def(name, "Wire(" + v.ty + ")");
        m().assign(name, v.ref());
        v = hw(name, v.ty);
      }
      auto zero = [&](auto &self, const string &path, const string &t) -> void {
        if (t.starts_with("Vec(")) {
          auto x = hw(path, t);
          for (int i = 0; i < x.size(); ++i)
            self(self, index(path, i), x.element());
          return;
        }
        if (!input.order.contains(t)) {
          auto w = hw(path, t).width();
          m().assign(path, constant
                               ? uintLit(0, w).ref()
                               : extract(v, offset + w - 1, offset, sc).ref());
          offset += w;
          return;
        }
        auto &fields = input.order.at(t);
        for (auto it = fields.rbegin(); it != fields.rend(); ++it)
          self(self, path + "." + *it, input.members.at(t).at(*it));
      };
      zero(zero, key, type);
      if (!constant && offset != v.width())
        reject("incompatible unpack width");
      v = hw(key, type);
    } else if (v.kind == V::Memory && (method == "read" || method == "write")) {
      require(v.kind == V::Memory, "expected SyncReadMem");
      auto args = split(r.need("("));
      require((method == "write" && args.size() == 3) ||
                  (method == "read" && args.size() == 1) || args.size() == 2,
              "bad memory arguments");
      auto addr = value(args[0], sc);
      auto dataOrEnable = args.size() == 1 ? uintLit(1) : value(args[1], sc);
      require(addr.width() == width(v.i), "memory address width");
      if (method == "write") {
        auto port = fresh(join(sc, "MPORT"));
        m().def(port,
                "memPort(" + v.name + ", write, " + addr.ref() + ", clock)");
        require(dataOrEnable.ty == v.ty ||
                    (dataOrEnable.vectorType() &&
                     dataOrEnable.element() == "U" &&
                     hw(port, v.ty).size() == dataOrEnable.size()),
                "memory write type " + dataOrEnable.ty + " v " + v.ty);
        if (args.size() == 3) {
          auto en = value(args[2], sc);
          require(en.size() == dataOrEnable.size(), "memory mask width");
          for (int j = 0; j < en.size(); ++j) {
            m().emit("when (" + en.at(j).ref() + ") {");
            m().assign(index(port, j), dataOrEnable.at(j).ref());
            m().emit("}");
          }
        } else
          m().assign(port, dataOrEnable.ref());
        v = V();
      } else {
        auto wire = fresh(sc.empty() ? "_WIRE" : "_" + sc + "_WIRE");
        bool inferred = inferredWidths.contains(addr.name);
        m().def(wire, "Wire(" + (inferred ? string("U") : addr.ty) + ")");
        m().assign(wire, "DontCare");
        m().emit("when (" + dataOrEnable.ref() + ") {");
        m().assign(wire, addr.ref());
        if (inferred) {
          auto padded =
              logic("|", hw(wire, addr.ty), uintLit(0, width(v.i)), sc);
          wire = extract(padded, width(v.i) - 1, 0, sc).ref();
        }
        auto port =
            fresh(!bind.empty() && r.code.empty() ? bind : join(sc, "MPORT"));
        m().def(port, "memPort(" + v.name + ", read, " + wire + ", clock)");
        m().emit("}");
        v = hw(port, v.ty);
      }
    } else if (method == "update" && v.ty == "GlobalHistory") {
      vector<V> args;
      for (auto part : split(r.need("(")))
        args.push_back(value(part, sc));
      Frame fields(*this);
      for (auto &[name, _] : input.members.at(v.ty))
        declare(name, member(v, name, sc, ""));
      v = apply(input.functions.at("update"), args, sc,
                r.code.empty() ? bind : "");
    } else if (method == "W")
      v.host();
    else if (method == "B" || method == "U" || method == "S") {
      int n = r.is("(") ? value(r.need("(")).count() : 0;
      if (method == "S") {
        int num = v.host();
        if (!n)
          n = 1 + std::bit_width(unsigned(num < 0 ? ~num : num));
        v = hw("(" + to_string(num) + ").S(" + to_string(n) + ".W)",
               "S" + to_string(n));
      } else
        v = uintLit(v.host(), n);
    } else if (method == "asUInt") {
      if (v.kind == V::List)
        v = concatenate(v.seq, sc, final);
      else if (input.order.contains(v.ty)) {
        auto pack = [&](auto &self, V obj, string bind) -> V {
          if (obj.vectorType()) {
            vector<V> elems;
            for (auto x : obj.values())
              elems.push_back(self(self, x, ""));
            return concatenate(elems, sc, bind);
          }
          if (!input.order.contains(obj.ty))
            return obj;
          auto &keys = input.order.at(obj.ty);
          vector<V> members;
          for (auto it = keys.rbegin(); it != keys.rend(); ++it)
            members.push_back(self(self, member(obj, *it, sc, ""), ""));
          return concatenate(members, sc, bind);
        };
        v = pack(pack, v, final);
      } else if (v.vectorType())
        v = concatenate(v.values(), sc, final);
      else if (v.ty.starts_with("S"))
        v = node(sc, "asUInt(" + v.ref() + ")", final, bits(v.width()));
      else if (!v.ty.starts_with("U"))
        reject("aggregate asUInt not supported");
    } else if (method == "asSInt") {
      v = node(sc, "asSInt(" + v.ref() + ")", final,
               "S" + to_string(v.width()));
    } else if (method == "litValue") {
      v = number(v.ref().substr(0, v.ref().find('.')));
    } else if (method == "asBool") {
      if (v.ty != "U1")
        v = node(sc, "asUInt(" + v.ref() + ")", final);
    } else if (method == "asBools" && v.ref() == uintLit(1).name) {
      auto x = v;
      v = V(V::List);
      v.seq.push_back(x);
    } else if (method == "asBools") {
      if (final.empty()) {
        auto lanes = unpack(v, sc);
        v = V(V::List);
        v.seq = std::move(lanes);
      } else {
        V out(V::List);
        for (int i = 0; i < v.width(); ++i)
          out.seq.push_back(extract(v, i, i, sc, final + "_" + to_string(i)));
        v = std::move(out);
      }
    } else if (method == "widthKnown")
      v = int(v.ty.size() > 1);
    else if (method == "getWidth")
      v = v.width();
    else if (method == "andR")
      v = node(sc, "andr(" + v.ref() + ")", final);
    else if (method == "orR" && v.kind == V::List)
      v = reduce(v.seq, "||", sc, final);
    else if (method == "orR")
      v = node(sc, "orr(" + v.ref() + ")", final);
    else if (method == "isOneOf") {
      auto parts = split(r.need("("));
      vector<V> matches;
      for (auto arg : parts)
        matches.push_back(logic("===", v, value(arg, sc), sc));
      v = reduce(matches, "||", sc, r.code.empty() ? bind : "");
    } else if (method == "filter" || method == "map" || method == "reduce" ||
               method == "scanLeft" || method == "scanRight" ||
               method == "foreach" || method == "foldLeft" ||
               (method == "size" && (v.kind == V::List || v.vectorType())) ||
               method == "length" || method == "zipWithIndex" ||
               method == "reverse" || method == "takeRight" ||
               method == "slice" || method == "drop" || method == "take" ||
               method == "contains")
      v = sequence(v, r, method, sc, bind);
    else
      v = member(v, method, sc, final);
  }
  return v;
}

void Run::connect(const V &dst, const V &src) {
  if (instantiateSource) {
    if (dst.ty == "FPUCtrlSigs" ||
        ((dst.ty == "FPInput" || dst.ty == "IntToFPInput") &&
         dst.name.find(".io.") != string::npos)) {
      m().connect(dst.ty, dst.ref(), src.ref());
      return;
    }
    if (dst.ty == "Valid_RegisterFileWritePort" &&
        dst.name.find(".io.") != string::npos) {
      m().connect(dst.ty, dst.ref(), src.ref());
      return;
    }
    if (dst.vectorType() && src.vectorType() && dst.size() != 0 &&
        dst.element() != "MicroOp") {
      m().assign(dst.ref(), src.ref());
      return;
    }
    if (dst.ty == "Valid_FFlagsResp" && dst.name.find(".io.") != string::npos &&
        src.name != "DontCare") {
      m().connect(dst.ty, dst.ref(), src.ref());
      return;
    }
    if (dst.ty.starts_with("Valid_") && src.ty.starts_with("DecoupledIO")) {
      for (string field : {".bits", ".valid"})
        m().assign(dst.ref() + field, src.ref() + field);
      return;
    }
  }
  if ((dst.ty == "MStatus" && instantiateSource) ||
      dst.ty.starts_with("IssueSlotIO")) {
    m().connect(dst.ty, dst.ref(), src.ref());
    return;
  }
  if (dst.ty == "MicroOp" &&
      (dst.name.find(".io.") != string::npos ||
       (dst.name.ends_with(".fflags.bits.uop") &&
        src.name.starts_with("io.")) ||
       dst.name.starts_with("issue_slots[")) &&
      src.name != "DontCare") {
    m().connect(dst.ty, dst.ref(), src.ref());
    return;
  }
  if (dst.vectorType() && dst.element().starts_with("RegisterFileReadPortIO") &&
      src.name == "DontCare") {
    for (int j = 0; j < dst.size(); ++j)
      for (string member : {"data", "addr"})
        m().assign(dst.at(j).ref() + "." + member, src.ref());
    return;
  }
  if (rocketCacheImpl && input.p.bundles.contains(dst.ty)) {
    if (src.name == "DontCare")
      m().emit("invalidate(" + dst.ty + ", " + dst.ref() + ")");
    else if (dst.name.find(".io.") != string::npos)
      m().connect(dst.ty, dst.ref(), src.ref());
    else
      m().assign(dst.ref(), src.ref());
    return;
  }
  if (linked && src.kind != V::List) {
    bool child =
        instanceParams.contains(dst.name.substr(0, dst.name.find('.')));
    if (dst.vectorType()) {
      if (src.name == "DontCare" || child) {
        for (int j = 0; j < dst.size(); ++j)
          connect(dst.at(j), src.name == "DontCare" ? src : src.at(j));
        return;
      }
      m().assign(dst.ref(), src.ref());
      return;
    }
    if (input.p.bundles.contains(dst.ty)) {
      if (isLsu() && dst.ty.starts_with("RenameValid_") &&
          src.ty.starts_with("DecoupledIO")) {
        for (string f : {".bits", ".valid"})
          m().assign(dst.ref() + f, src.ref() + f);
        return;
      }
      if (src.name == "DontCare") {
        m().emit("invalidate(" + dst.ty + ", " + dst.name + ")");
        return;
      }
      if (child && dst.ty.starts_with("Valid_U")) {
        for (string key : {".bits", ".valid"})
          m().assign(dst.ref() + key, src.ref() + key);
      } else if (child ||
                 (isLsu() &&
                  (src.name.find(".io.in[") != string::npos ||
                   (dst.ty == "HellaCacheExceptions" && src.ty != dst.ty))) ||
                 (dst.ty == "Valid_SFenceReq" && src.name.starts_with("io.")))
        m().connect(dst.ty, dst.ref(), src.ref());
      else
        m().assign(dst.ref(), src.ref());
      return;
    }
  }
  if (!frontModules.empty() || cache) {
    if (cache && src.name != "DontCare") {
      if (dst.ty == "L1Metadata") {
        for (string field : {"tag", "coh.state"})
          m().assign(dst.name + "." + field, src.name + "." + field);
        return;
      }
      if (dst.ty == "ClientMetadata" && dst.name.find(".io.") != string::npos) {
        m().assign(dst.name + ".state", src.name + ".state");
        return;
      }
      if (dst.name == "mshrs.io.prober_state") {
        for (string f : {"bits", "valid"})
          m().assign(dst.name + "." + f, src.name + "." + f);
        return;
      }
    }
    if (dst.ty == "L1DataReadReq") {
      for (string f : {"addr", "way_en"})
        m().assign(dst.name + "." + f, src.name + "." + f);
      return;
    }
    auto child = dst.name.find(".io.") != string::npos;

    if (dst.ty == "FrontendErrors" && src.name == "DontCare") {
      for (string field : {"bits", "valid"})
        m().assign(dst.ref() + ".bus." + field, src.name);
      return;
    }
    if (src.name != "DontCare") {
      if (child && dst.vectorType()) {
        require(dst.size() == src.size(), "frontend vector length");
        for (int j = 0; j < dst.size(); ++j)
          m().assign(dst.at(j).ref(), src.at(j).ref());
        return;
      }
      if (!child && dst.vectorType() && dst.element() == "FTQInfo") {
        m().assign(dst.ref(), src.ref());
        return;
      }
      if (child && dst.ty.starts_with("RenameValid_U")) {
        for (string field : {"bits", "valid"})
          m().assign(dst.ref() + "." + field, src.ref() + "." + field);
        return;
      }
      if (child && (input.order.contains(dst.ty) || dst.ty == "MStatus")) {
        m().connect(dst.ty, dst.ref(), src.ref());
        return;
      }
    }
  }
  if (src.name == "DontCare" && dst.vectorType()) {
    for (int j = 0; j < dst.size(); ++j)
      connect(dst.at(j), src);
    return;
  }
  if (src.name == "DontCare" && input.order.contains(dst.ty)) {
    m().emit("invalidate(" + dst.ty + ", " + dst.name + ")");
    return;
  }
  if (src.kind == V::List) {
    if (dst.size() != src.size())
      reject("assignment vector lengths differ");
    for (int i = 0; i < src.size(); ++i)
      connect(dst.at(i), src.at(i));
    return;
  }
  // Wire/reg sinks with mixed directions are connected field by field.
  if (dst.ty == "FTQBundle" && !dst.name.starts_with("io.")) {
    auto &fields = input.order.at(dst.ty);
    for (auto it = fields.rbegin(); it != fields.rend(); ++it)
      m().assign(dst.ref() + "." + *it, src.ref() + "." + *it);
    return;
  }
  if (dst.vectorType() && !input.members.contains(dst.element()) &&
      dst.name.find(".io.") != string::npos) {
    require(dst.size() == src.size(), "child Vec length mismatch");
    for (int i = 0; i < dst.size(); ++i)
      connect(dst.at(i), src.at(i));
    return;
  }
  if (dst.vectorType() && input.members.contains(dst.element())) {
    if (dst.size() != src.size())
      reject("aggregate vector lengths differ");
    for (int i = 0; i < dst.size(); ++i) {
      auto d = dst.at(i), s = src.at(i);
      if (d.ty.starts_with("RenameValid_U") || d.ty.starts_with("Valid_U")) {
        m().assign(d.name + ".bits", s.name + ".bits");
        m().assign(d.name + ".valid", s.name + ".valid");
      } else
        m().connect(d.ty, d.name, s.name);
    }
  } else if (dst.ty.starts_with("Valid_U") &&
             factory.filename.starts_with("issue-")) {
    for (string f : {".bits", ".valid"})
      m().assign(dst.ref() + f, src.ref() + f);
  } else if (dst.ty == "BrUpdateInfo")
    m().connect(dst.ty, dst.ref(), src.ref());
  else
    m().assign(dst.ref(), src.ref());
}

void Run::when(Reader &r) {
  auto cond = value(r.need("("), prefix);
  m().emit("when (" + cond.ref() + ") {");
  block(r.need("{"));
  if (r.take(".")) {
    m().emit("} else {");
    if (r.take("elsewhen"))
      when(r);
    else {
      r.need("otherwise");
      block(r.need("{"));
    }
  }
  m().emit("}");
}

V Run::block(Code c, bool returns, const string &bind) {
  while (!c.empty()) {
    auto s = nextStmt(c);
    try {
      if (c.empty() && returns) {
        if (s[0].text == "return")
          s = s.subspan(1);
        return value(s, prefix, bind);
      }
      execute(s);
    } catch (const std::exception &e) {
      throw std::runtime_error(input.filename(factory) + ":" +
                               to_string(s[0].line) + " " + e.what());
    }
  }
  if (returns)
    reject("missing result");
  return V();
}

void Run::execute(Code s) {
  if (s.size() == 1 && s.front().text == ";")
    return;
  if (s.size() > 3 && s[1].text == "++" && s[2].text == "=") {
    auto valueList = value(s.subspan(3));
    auto &list = vars.at(s[0].text).seq;
    for (auto &a : valueList.seq)
      list.push_back(a);
    return;
  }
  if (s.size() > 2 && s[0].text != "val" && s[1].text == "(" &&
      s[2].text == "=") {
    auto idx = value(s[1].args).count();
    vars.at(s[0].text).seq.at(idx) = value(s.subspan(3));
    return;
  }
  if (s.size() > 2 &&
      (s[1].text == "+=" || (s[1].text == "+" && s[2].text == "="))) {
    if (vars.contains(s[0].text) && vars.at(s[0].text).kind == V::List) {
      vars.at(s[0].text).seq.push_back(
          value(s.subspan(s[1].text == "+=" ? 2 : 3)));
      return;
    }
    vars[s[0].text] =
        integer(s[0].text) + value(s.subspan(s[1].text == "+=" ? 2 : 3)).host();
    return;
  }
  if (rocketCacheImpl && cacheStatement(s))
    return;
  if (cache && s[0].text == "replacer") {
    require(s.back().text == "miss", "invalid replacement method");
    m().assign("replace", uintLit(1).ref());
    return;
  }
  Reader r{s};
  if (linked) {
    if (r.is("override")) {
      r.need("override");
      r.need("def");
      r.need("toString");
      r.need(":");
      r.need("String");
      r.need("=");
      r.need("(");
      r.done();
      return;
    }
    if (s.size() > 2 && s[0].text == "val") {
      auto id = s[1].text;
      if (id == "issStr" || id == "fpPipelineStr")
        return;
      if (id == "perfEvents") {
        performance(s.subspan(3));
        return;
      }
      if (id == "idle_cycles") {
        Reader wide{s.subspan(3)};
        for (string w :
             {"freechips", ".", "rocketchip", ".", "util", ".", "WideCounter"})
          wide.need(w);
        int n = value(wide.need("(")).count();
        wide.done();
        int lo = width(n);
        int hi = n - lo;
        auto small = hw("small", bits(lo)), large = hw("large", bits(hi));
        m().def("small", "RegInit(" + small.ty + ", clock, reset, " +
                             literal(0, lo) + ")");
        auto incr = node("", "add(small, " + literal(1) + ")", "nextSmall",
                         bits(lo + 1));
        auto en = logic("===", uintLit(0), uintLit(0), "");
        m().emit("when (" + en.ref() + ") {");
        m().assign("small", incr.ref());
        m().emit("}");
        m().def("large", "RegInit(" + large.ty + ", clock, reset, " +
                             literal(0, hi) + ")");
        auto carry = extract(incr, lo, lo, "large");
        auto enable =
            logic("&&", carry, logic("===", uintLit(0), uintLit(0), "large"),
                  "large");
        m().emit("when (" + enable.ref() + ") {");
        m().assign("large", logic("+", large, uintLit(1), "large_r").ref());
        m().emit("}");
        auto counter = node("", "cat(large, small)", "value", bits(n));
        vars[id] = hw("", "Counter");
        input.members["Counter"] = {{"value", counter.ty}};
        vars["counterBits"] = counter;
        vars["smallWidth"] = lo;
        return;
      }
      if (s[2].text == ":" && find(s, "Enum") == s.size()) {
        auto pos = find(s, "=");
        if (pos == s.size())
          reject("missing initializer");
        auto name = join(prefix, id);
        declare(id, value(s.subspan(pos + 1), name, name));
        return;
      }
    }
    if (s[0].text == "idle_cycles" && s.size() > 2 && s[1].text == ":=") {
      auto v = value(s.subspan(2));
      m().assign("small", v.ref());
      m().assign("large", logic(">>", v, lookup("smallWidth"), "large").ref());
      return;
    }
  }
  if (s.front().text == "val" && find(s, "Enum") < s.size()) {
    r.need("val");
    vector<string> symbols;
    while (!r.take("Nil")) {
      symbols.push_back(r.next().text);
      if (!r.take("::")) {
        r.need(":");
        r.need(":");
      }
    }
    r.need("=");
    r.need("Enum");
    auto n = value(r.need("(")).count();
    r.done();
    require(n == int(symbols.size()), "enum arity");
    for (int j = 0; j < n; ++j)
      vars[symbols[j]] = uintLit(j, width(n));
    return;
  }
  if (r.take("dontTouch")) {
    auto target = value(r.need("("));
    if (input.p.top == "BoomTile")
      preserve(input.p, m().cls, target.ref(), target.ty);
    r.done();
    return;
  }
  if (auto n = find(s, "<>"); n < s.size()) {
    auto a = value(s.first(n)), b = value(s.subspan(n + 1));
    if (instantiateSource) {
      if (b.name == "DontCare")
        m().emit("invalidate(" + a.ty + ", " + a.ref() + ")");
      else if (a.ty.starts_with("DecoupledIO") &&
               b.name.find(".io.") != string::npos && a.name.starts_with("io."))
        m().connectReadyValid(a.ref(), b.ref());
      else
        m().assign(a.ref(), b.ref());
      return;
    }
    if (linked && a.ty != "TLBPTWIO") {
      if (a.ty == "CustomCSRIO")
        m().connect(a.ty, a.ref(), b.ref());
      else if (a.vectorType() &&
               (a.size() == 0 || a.name.find(".dis_uops") != string::npos)) {
        for (int i = 0; i < a.size(); ++i)
          m().assign(a.at(i).ref(), b.at(i).ref());
      } else
        m().assign(a.ref(), b.ref());
      return;
    }
    if (cache && !rocketCacheImpl) {
      if (a.name.starts_with("nodeOut.") || a.name.starts_with("io.lsu."))
        m().connectReadyValid(a.ref(), b.ref());
      else
        m().assign(a.ref(), b.ref());
    } else if (a.ty == "TLBPTWIO" && b.ty == a.ty) {
      for (string field : {"customCSRs", "pmp", "gstatus", "hstatus", "status",
                           "vsatp", "hgatp", "ptbr", "resp"}) {
        if (field == "pmp") {
          for (int i = 0; i < integer("nPMPs"); ++i)
            m().assign(index(b.ref() + "." + field, i),
                       index(a.ref() + "." + field, i));
        } else
          m().assign(b.ref() + "." + field, a.ref() + "." + field);
      }
      m().connectReadyValid(a.ref() + ".req", b.ref() + ".req");
    } else if (a.ty.starts_with("RenameDecoupled_") && a.ty == b.ty)
      m().connectReadyValid(a.ref(), b.ref());
    else if (a.ty.starts_with("FrontDecoupled_") && a.ty == b.ty)
      m().assign(a.ref(), b.ref());
    else
      reject("unsupported bidirectional connection " + a.ty + " and " + b.ty);
    return;
  }
  if (s.size() > 2 && s[0].text == "val" && s[1].text == "(") {
    r.need("val");
    auto outputs = split(r.need("("));
    r.need("=");
    if (isLsu() && !r.is("{")) {
      auto tuple = value(r.code);
      require(int(outputs.size()) == tuple.size(), "tuple arity");
      for (size_t j = 0; j < outputs.size(); ++j)
        declare(outputs[j].front().text, tuple.at(j));
      return;
    }
    auto body = r.need("{");
    r.done();
    require(!body.empty() && body.back().text == "(", "expected tuple return");
    auto names = split(body.back().args);
    require(names.size() == outputs.size(), "tuple arity");
    body = body.first(body.size() - 1);
    vector<V> results;
    {
      Frame frame(*this);
      while (!body.empty()) {
        auto stmt = nextStmt(body);
        require(stmt.size() > 1 && stmt[0].text == "val",
                "expected tuple binding");
        for (size_t j = 0; j < outputs.size(); ++j) {
          require(names[j].size() == 1 && outputs[j].size() == 1,
                  "tuple return name");
          if (names[j][0].text == stmt[1].text) {
            returnName = stmt[1].text;
            returnAs = outputs[j][0].text;
          }
        }
        execute(stmt);
        returnName.clear();
        returnAs.clear();
      }
      for (auto item : names)
        results.push_back(value(item));
    }
    for (size_t j = 0; j < outputs.size(); ++j)
      declare(outputs[j][0].text, std::move(results[j]));
    return;
  }
  if (r.take("val") || r.take("var")) {
    auto name = r.next().text;
    if (r.take(":")) {
      r.next();
      r.need("=");
      r.need("null");
      r.done();
      declare(name, V(V::Signal), true);
      return;
    }
    r.need("=");

    string scope = join(prefix, name);
    auto bind = name == returnName && !returnAs.empty() ? returnAs : scope;
    auto v = value(r.code, scope, bind);
    if (v.kind == V::Signal && !v.name.empty() && v.name.starts_with(bind))
      sourceNames[v.name] = scope;
    declare(name, std::move(v),
            s[0].text == "var" || (s.size() > 3 && s[3].text == "Array"));
    return;
  }
  if (r.take("switch")) {
    auto selector = value(r.need("("));
    Reader cases{r.need("{")};
    r.done();
    int depth = 0;
    while (!cases.code.empty()) {
      cases.need("is");
      auto cond = logic("===", value(cases.need("(")), selector, "");
      m().emit("when (" + cond.ref() + ") {");
      block(cases.need("{"));
      ++depth;
      if (!cases.code.empty())
        m().emit("} else {");
    }
    for (int j = 0; j < depth; ++j)
      m().emit("}");
    return;
  }
  if (r.take("class")) {
    auto id = r.next().text;
    r.need("extends");
    if (!r.take("Bundle"))
      r.need("BoomBundle");
    bundle(r.need("{"), id);
    r.done();
    return;
  }
  if (r.take("def")) {
    auto method = r.next().text;
    if (isLsu() && (method == "ldq_read" || method == "stq_read" ||
                    method == "widthMap" || method == "lsu_sched")) {
      input.functions[method] = s;
      return;
    }
    if (method != "fuInput" && method != "upconvert" &&
        method != "is_invalid" && method != "is_valid" &&
        method != "SaturatingCounterOH" && method != "encodeVirtualAddress" &&
        method != "isRVC" && method != "inc" && method != "rotateLeft" &&
        method != "GetRowIdx" && method != "GetBankIdx" &&
        method != "compact_to_uop" && method != "uop_to_compact" &&
        method != "MatchBank")
      reject("unsupported method " + method);
    input.functions[method] = s;
    return;
  }
  if (r.take("require")) {
    if (!value(split(r.need("(")).at(0)).host())
      reject("failed require");
    r.done();
    return;
  }
  if (s.size() >= 3 && s[1].text == "." && s[2].text == "suggestName") {
    auto root = r.next().text;
    r.need(".");
    r.need("suggestName");
    Reader args{r.need("(")};
    r.done();
    auto quoted = args.next().text;
    args.done();
    if (!quoted.starts_with('"') || !quoted.ends_with('"'))
      reject("bad suggested name");
    auto id = quoted.substr(1, quoted.size() - 2);
    auto &last = m().cls.body.back();
    if (!last.starts_with("val " + root + " = "))
      reject("suggestName requires fresh data");
    last.replace(4, root.size(), id);
    vars.at(root).name = id;
    sourceNames[id] = root;
    return;
  }
  if (r.take("for")) {
    Reader gen{r.need("(")};
    auto n = find(gen.code, "<-");
    if (n == gen.code.size())
      reject("invalid Scala generator");
    auto pat = gen.code.first(n);
    V items(V::List);
    auto range = gen.code.subspan(n + 1);
    auto to = find(range, "to"), by = find(range, "by");
    if (to < by && by < range.size()) {
      auto start = value(range.first(to)).count(),
           end = value(range.subspan(to + 1, by - to - 1)).count();
      auto step = value(range.subspan(by + 1)).host();
      require(step == -1 || step == 1, "range step");
      for (int i = start; step > 0 ? i <= end : i >= end; i += step)
        items.seq.emplace_back(i);
    } else
      items = value(range);
    auto body = r.is("{") ? r.need("{") : r.code;
    for (auto &v : items.values()) {
      Frame locals(*this);
      unpackPattern(pat, v);
      block(body);
    }
    return;
  }
  if (r.take("when")) {
    when(r);
    r.done();
    return;
  }
  if (r.take("if")) {
    bool cond = value(r.need("(")).host();
    if (r.is("{")) {
      auto yes = r.need("{");
      if (cond)
        block(yes);
      if (r.take("else")) {
        if (r.is("if")) {
          if (!cond)
            execute(r.code);
          return;
        }
        auto no = r.need("{");
        if (!cond)
          block(no);
      }
      r.done();
    } else {
      auto alt = find(r.code, "else");
      if (cond)
        execute(r.code.first(alt));
      else if (alt < r.code.size())
        execute(r.code.subspan(alt + 1));
    }
    return;
  }
  if (r.take("assert")) {
    auto args = split(r.need("("));
    r.done();
    if (args.empty() || args.size() > 2)
      reject("malformed assertion");
    const auto scope = rocketCacheImpl ? prefix : "";
    auto pred = value(args[0], scope);
    if (pred.kind == V::Int) {
      require(pred.host(), "host assertion");
      return;
    }
    auto reset = node(scope, "asUInt(reset)");
    auto active = node(scope, "eq(" + reset.name + ", " + literal(0) + ")");
    m().emit("when (" + active.name + ") {");
    auto failed = node(scope, "eq(" + pred.ref() + ", " + literal(0) + ")");
    m().emit("when (" + failed.name + ") {");
    string msg = "Assertion failed";
    if (args.size() == 2) {
      msg += ": ";
      Reader text{args[1]};
      while (!text.code.empty()) {
        auto token = text.next().text;
        if (token == "s") {
          token = text.next().text;
          auto pos = token.find("$");
          require(pos != string::npos, "unsupported interpolation");
          auto end = token.find_first_not_of(
              "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_",
              pos + 1);
          token.replace(
              pos, end - pos,
              to_string(integer(token.substr(pos + 1, end - pos - 1))));
        }
        if (token.starts_with('"'))
          msg += token.substr(1, token.size() - 2);
        else
          msg += to_string(integer(token));
        if (!text.code.empty())
          text.need("+");
      }
    }
    auto line = s[0].line;
    auto &src = factory.source.lines.at(line - 1);
    msg += "\\n    at " + input.filename(factory) + ":" + to_string(line) + " ";
    for (auto ch : src.substr(src.find_first_not_of(" \t"))) {
      if (ch == '"' || ch == '\\')
        msg += '\\';
      msg += ch;
    }
    m().def(fresh(join(scope, "printf")), "printf(clock, \"" + msg + "\\n\")");
    m().emit("}");
    m().def(fresh(join(scope, "assert")),
            "assert(clock, " + pred.ref() + ", \"\")");
    m().emit("}");
    return;
  }
  if (auto n = find(s, ":="); n < s.size()) {
    auto dest = value(s.first(n));
    auto name = dest.ref();
    auto p = name.find_first_of(".[");
    auto root = name.substr(0, p);
    if (sourceNames.contains(root))
      name.replace(0, root.size(), sourceNames.at(root));
    if (isLsu())
      for (auto i = name.find('['); i != string::npos; i = name.find('[', i)) {
        auto end = name.find(']', i);
        require(end != string::npos, "unterminated index");
        if (std::isdigit(static_cast<unsigned char>(name[i + 1])))
          i = end;
        else
          name.erase(i, end + 1 - i);
      }
    if (name.ends_with("]")) {
      auto i = name.rfind('[');
      if (i != string::npos &&
          !std::isdigit(static_cast<unsigned char>(name[i + 1])))
        name.resize(i);
    }
    auto sc =
        s.back().text == "asBools" ||
                (n + 1 < s.size() && dest.vectorType() &&
                 (s[n + 1].text == "VecInit" || s[n + 1].text == "widthMap"))
            ? ""
            : flat(name);
    if (root.starts_with("_WIRE") ||
        (instantiateSource && !root.empty() &&
         std::isupper(static_cast<unsigned char>(root[0]))))
      sc = "";
    if (cache && n + 3 < s.size() && s[n + 1].text == "new" &&
        s[n + 2].text == "StoreGen") {
      auto args = split(s[n + 3].args);
      require(args.size() == 4, "StoreGen arguments");
      auto typ = value(args[0], sc);
      auto addr = value(args[1], sc);
      m().assign(dest.ref(), cache("storeMask", sc, {typ.ref(), addr.ref()}));
      return;
    }
    auto src = value(
        s.subspan(n + 1),
        linked && dest.vectorType() && find(s, "map") < s.size() ? "" : sc);
    connect(dest, src);
    return;
  }
  if (s.size() > 2 && s[1].text == "=") {
    if (!mutableVars.contains(s[0].text))
      reject("assignment to unknown or immutable var " + s[0].text);
    vars[s[0].text] = value(s.subspan(2), prefix);
    return;
  }
  if (find(s, "write") < s.size() || find(s, "foreach") < s.size() ||
      find(s, "map") < s.size()) {
    value(s);
    return;
  }
  reject("unsupported rename statement " + s[0].text);
}

// Make the two-level programmable logic array. expandPLA lowers each product
// through the standard Chisel bit selection and balanced concatenation tree.
V Run::pla(const string &name, const V &addr,
           const rename_decode::Table &table) {
  auto base = name + "_decoded";
  auto src = base + "_plaInput", inv = base + "_invInputs";
  auto orKey = base + "_orMatrixOutputs", invKey = base + "_invMatrixOutputs";
  int size = table.defaults.size();
  m().def(src, "Wire(" + addr.ty + ")");
  m().def(inv, "not(" + src + ")");
  m().def(base, "Wire(" + bits(size) + ")");
  auto product = [&](int i) {
    return base + "_andMatrixOutputs_" + to_string(i) + "_2";
  };
  for (auto &term : table.terms)
    if (term.pattern.find_first_not_of('?') != string::npos)
      m().def(product(term.index),
              "product(" + src + ", " + inv + ", \"" + term.pattern + "\")");
  vector<V> outputs;
  for (int i = 0; i < size; ++i) {
    vector<V> hits;
    for (auto &term : table.terms)
      if (term.outputs >> i & 1)
        hits.push_back(term.pattern.find_first_not_of('?') == string::npos
                           ? uintLit(1)
                           : hw(product(term.index)));
    if (hits.empty()) {
      outputs.push_back(uintLit(0));
      continue;
    }
    std::reverse(hits.begin(), hits.end());
    auto cat = concatenate(hits, orKey, "");
    outputs.push_back(node(orKey, "orr(" + cat.ref() + ")"));
  }
  auto out = concatenate(outputs, orKey, orKey);
  vector<V> inverted;
  for (int i = 0; i < size; ++i) {
    auto x = extract(out, i, i, invKey);
    if (table.defaults[size - i - 1] == '1')
      x = node(invKey, "not(" + x.ref() + ")");
    inverted.push_back(x);
  }
  m().assign(base, concatenate(inverted, invKey, invKey).name);
  m().assign(src, addr.ref());
  return hw(base, bits(size));
}

void Run::branchDecode(const Tree &t) {
  auto &decode = input.load(t.boom / "exu/decode.scala");
  auto &instructions = input.load(t.rocket / "rocket/Instructions.scala");

  Scala logic(readSource(t.rocket / "rocket/Decode.scala"));
  logic.seek("decoder(QMCMinimizer, addr, TruthTable(mapping,default))");
  auto scalar = classBody(input.constants.root, "ScalarOpConstants");
  auto isa = classBody(input.constants.root, "RISCVConstants");
  for (string key : {"CFI_JALR", "CFI_JAL", "CFI_BR", "CFI_X", "X", "Y", "N"})
    vars[key] = value(definition(scalar, key));
  for (string key : {"RA", "X0", "RD_MSB", "RD_LSB", "RS1_MSB", "RS1_LSB"})
    vars[key] = value(definition(isa, key));
  for (size_t i = 0; i + 1 < isa.size(); ++i) {
    if (isa[i].text != "def")
      continue;
    auto name = isa[i + 1].text;
    if (name == "ComputeBranchTarget" || name == "ComputeJALTarget")
      input.functions[name] = isa.subspan(i);
  }
  auto body = classBody(decode.root, "BranchDecode");
  bundle(classBody(decode.root, "BranchDecodeSignals"), "RenameBranchSignals");
  input.members["BranchDecodeSignals"] =
      input.members.at("RenameBranchSignals");
  if (!input.p.bundles.contains("BranchDecodeSignals"))
    input.p.bundles["BranchDecodeSignals"] =
        input.p.bundles.at("RenameBranchSignals");
  Reader decl{nextStmt(body)};
  decl.need("val");
  decl.need("io");
  decl.need("=");
  decl.need("IO");
  Reader obj{decl.need("(")};
  decl.done();
  obj.need("new");
  obj.need("Bundle");
  auto port = bundle(obj.need("{"), "BranchDecode_RenamePorts");
  obj.done();
  Module local(input.p, "BranchDecode", "BranchDecode", "io", port);
  module = &local;
  vars["io"] = hw("io", port);
  Reader dec{nextStmt(body)};
  dec.need("val");
  auto id = dec.next().text;
  dec.need("=");
  for (string word :
       {"freechips", ".", "rocketchip", ".", "rocket", ".", "DecodeLogic"})
    dec.need(word);
  auto args = split(dec.need("("));
  dec.done();
  if (args.size() != 3)
    reject("bad DecodeLogic arguments");
  auto flags = [&](Code c) {
    Reader list{c};
    list.need("List");
    if (list.is("["))
      list.need("[");
    string s;
    for (auto e : split(list.need("("))) {
      auto pat = value(e);
      if (pat.kind != V::Pattern || pat.name.size() != 1)
        reject("expected one-bit decode output");
      s += pat.name;
    }
    list.done();
    return s;
  };
  auto defaults = flags(args[1]);
  Reader seq{args[2]};
  if (!seq.take("Array"))
    seq.need("Seq");
  seq.need("[");
  auto rows = split(seq.need("("));
  seq.done();
  auto index = find(instructions.root, "Instructions");
  if (index + 1 >= instructions.root.size())
    reject("missing instruction definitions");
  auto &defs = instructions.root[index + 1].args;
  std::map<string, string> table;
  for (auto row : rows) {
    Reader item{row};
    auto key = item.next().text;
    item.need("->");
    auto pattern = value(definition(defs, key, "def"));
    vars[key] = pattern;
    if (!table.emplace(pattern.name, flags(item.code)).second)
      reject("duplicate decode term");
  }
  auto result = pla(id, value(args[0]), minimize(table, defaults));
  V list(V::List);
  for (int i = result.width() - 1; i >= 0; --i)
    list.seq.push_back(
        extract(result, i, i, id, id + "_" + to_string(list.seq.size())));
  vars[id] = list;
  block(body);
  native::expandPLA(local.cls.body);
  if (t.boom.filename() != "v3")
    decodeUnit(t, decode.root, instructions.root, defs);
}
Code objectBody(Code root, const string &name) {
  for (size_t i = 0; i + 2 < root.size(); ++i)
    if (root[i].text == "object" && root[i + 1].text == name) {
      auto body = root.subspan(i + 2);
      auto idx = find(body, "{");
      if (idx != body.size())
        return body[idx].args;
    }
  reject("missing object " + name);
}
// The lazy frontend exports the instruction-cache master and a reset-vector
// BundleBridge. Negotiate these ports before running BoomFrontendModule, just
// as LazyModuleImp instantiates the child cache before executing its body.
void Run::frontend(const Tree &t, const Boundary &boundary, const Value &tile,
                   Code predictor) {
  auto root = Code(factory.source.root);
  auto &core = tile.at("core");
  auto &icache = tile.at("icache");
  auto &p = input.p;
  auto params = classBody(root, "HasBoomFrontendParameters");
  auto scalar = classBody(input.constants.root, "ScalarOpConstants");
  auto isa = classBody(input.constants.root, "RISCVConstants");
  for (string id : {"BSRC_1", "BSRC_2", "BSRC_3", "BSRC_4", "BSRC_C", "CFI_BR",
                    "CFI_JAL", "CFI_JALR"})
    vars[id] = value(definition(scalar, id));
  for (string id :
       {"enableGHistStallRepair", "enableRasTopRepair", "enableBTBFastRepair"})
    vars[id] = int(core.at(id).asBool());
  vars["useBPD"] = int(core.at("enableBranchPrediction").asBool());
  vars["useSlowBTBRedirect"] = int(core.at("enableSlowBTBRedirect").asBool());
  vars["useRAS"] = int(core.at("numRasEntries").asInt() > 0);
  vars["coreInstBytes"] = core.at("useCompressed").asBool() ? 2 : 4;
  for (string key : {"nBreakpoints", "mcontextWidth", "scontextWidth", "nPMPs"})
    vars[key] = core.at(key).asInt();
  for (string key : {"nTLBSets", "nTLBWays"})
    vars[key] = icache.at(key).asInt();
  vars["reset"] = hw("reset", "Reset");
  for (auto src : {params, isa})
    for (size_t i = 0; i + 1 < src.size(); ++i)
      if (src[i].text == "def") {
        auto name = src[i + 1].text;
        if (name == "ExpandRVC" || name == "nextFetch" || name == "bankMask" ||
            name == "fetchMask")
          input.functions[name] = src.subspan(i);
      }
  auto history = classBody(root, "GlobalHistory");
  for (size_t j = 0; j + 1 < history.size(); ++j)
    if (history[j].text == "def" &&
        (history[j + 1].text == "===" || history[j + 1].text == "=/=")) {
      auto method = history.subspan(j);
      input.functions["history" + history[j + 1].text] = nextStmt(method);
    }
  for (string cls : {"BranchPrediction", "BranchPredictionBundle",
                     "BranchPredictionRequest"})
    bundle(classBody(predictor, cls), cls);
  auto predictorBody = classBody(predictor, "BranchPredictor");
  Reader predIo{nextStmt(predictorBody)};
  for (string w : {"val", "io", "=", "IO"})
    predIo.need(w);
  Reader ctor{predIo.need("(")};
  predIo.done();
  ctor.need("new");
  ctor.need("Bundle");
  bundle(ctor.need("{"), "BranchPredictor_RenamePorts");
  ctor.done();
  Source rocketFront(t.rocket / "rocket/Frontend.scala");
  bundle(classBody(rocketFront.root, "FrontendPerfEvents"),
         "FrontendPerfEvents");
  auto lazy = classBody(root, "BoomFrontend");
  auto consume = [&](Code expr, std::initializer_list<string> words) {
    Reader line{expr};
    for (auto &w : words)
      line.need(w);
    line.done();
  };
  Reader imp{nextStmt(lazy)};
  for (string w : {"lazy", "val", "module", "=", "new", "BoomFrontendModule"})
    imp.need(w);
  consume(imp.need("("), {"this"});
  imp.done();
  Reader ic{nextStmt(lazy)};
  ic.need("val");
  auto child = ic.next().text;
  ic.need("=");
  ic.need("LazyModule");
  Reader lazyCache{ic.need("(")};
  ic.done();
  for (string w : {"new", "boom", ".", "v4", ".", "ifu", ".", "ICache"})
    lazyCache.need(w);
  consume(lazyCache.need("("),
          {"icacheParams", ",", "staticIdForMetadataUseOnly"});
  lazyCache.done();
  consume(nextStmt(lazy), {"val", "masterNode", "=", child, ".", "masterNode"});
  Reader bridge{nextStmt(lazy)};
  bridge.need("val");
  auto sink = bridge.next().text;
  bridge.need("=");
  bridge.need("BundleBridgeSink");
  consume(bridge.need("["), {"UInt"});
  Reader closure{bridge.need("(")};
  bridge.done();
  closure.need("Some");
  Reader fn{closure.need("(")};
  closure.done();
  Reader{fn.need("(")}.done();
  fn.need("=>");
  fn.need("UInt");
  consume(fn.need("("), {"masterNode", ".", "edges", ".", "out", ".", "head",
                         ".", "bundle", ".", "addressBits", ".", "W"});
  fn.done();
  require(lazy.empty() && child == "icache" && sink == "resetVectorSinkNode",
          "unsupported frontend graph");
  unsigned address = boundary.addressBits ? boundary.addressBits : 32;
  require(address == 32 && (!boundary.resetVectorBits ||
                            boundary.resetVectorBits == address),
          "incompatible reset vector width");
  vars["paddrBits"] = int(address);
  auto bus = input.valid(bits(address));
  input.addType("FrontendErrors", {"bus: " + bus}, {{"bus", bus}});
  bundle(classBody(root, "BoomFrontendIO"), "BoomFrontendIO");
  auto io = bundle(classBody(root, "BoomFrontendBundle"), "BoomFrontendBundle");
  string autoType = "FrontDiplomacy";
  record(p, autoType,
         {"icache_master_out: TLBundle_2",
          "flip reset_vector_sink_in: " + bits(address)});
  Module local(p, "BoomFrontend", "BoomFrontend", "auto", autoType);
  module = &local;
  auto &ports = local.cls.ports;
  ports.replace(0, 4, program_detail::word(4));
  ports += program_detail::field("io", true) + parseType(io, p.bundles).encoded;
  auto body = classBody(root, "BoomFrontendModule");
  Reader decl{nextStmt(body)};
  for (string w : {"val", "io", "=", "IO"})
    decl.need(w);
  Reader ioClass{decl.need("(")};
  decl.done();
  ioClass.need("new");
  ioClass.need("BoomFrontendBundle");
  consume(ioClass.need("("), {"outer"});
  ioClass.done();
  vars["io"] = hw("io", io);
  local.instantiate(child, "ICache");
  auto reset = sink + "In";
  local.def(reset, "Wire(" + bits(address) + ")");
  local.assign(reset, "DontCare");
  local.assign(reset, "auto.reset_vector_sink_in");
  local.assign(child + ".auto.master_out.d", "auto.icache_master_out.d");
  local.connectReadyValid("auto.icache_master_out.a",
                          child + ".auto.master_out.a");

  // Only the members used by this generator are required from external
  // Rocket IP. All payloads crossing the BOOM fetch pipeline are constructed
  // above directly from their Bundle declarations.
  auto &fields = input.members;
  fields["TLBPTWIO"] = {{"req", "PTWRequest"}, {"status", "MStatus"}};
  fields["PTWRequest"] = {{"ready", "U1"}, {"valid", "U1"}};
  fields["MStatus"]["prv"] = "U2";
  fields["MStatus"]["v"] = "U1";
  fields["TLBResp"] = {{"paddr", bits(address)},
                       {"miss", "U1"},
                       {"ae", "TLBExceptions"},
                       {"pf", "TLBExceptions"}};
  fields["TLBExceptions"] = {{"inst", "U1"}};
  fields["TLBReq"] = {
      {"cmd", "U5"},         {"vaddr", bits(integer("vaddrBitsExtended"))},
      {"passthrough", "U1"}, {"prv", "U2"},
      {"v", "U1"},           {"size", "U3"}};
  fields["TLBRequest"] = {{"valid", "U1"}, {"bits", "TLBReq"}};
  fields["ITLB_IO"] = {{"req", "TLBRequest"},
                       {"ptw", "TLBPTWIO"},
                       {"kill", "U1"},
                       {"resp", "TLBResp"},
                       {"sfence", input.valid("SFenceReq")}};
  fields["SFenceReq"] = {{"addr", bits(integer("vaddrBitsExtended") - 1)}};
  fields["ICacheRequest"] = {{"addr", bits(integer("vaddrBitsExtended"))}};
  fields["ICacheResponse"] = {{"data", bits(integer("fetchBytes") * 8)}};
  fields["ICReq"] = {{"valid", "U1"}, {"bits", "ICacheRequest"}};
  fields["ICResp"] = {{"valid", "U1"}, {"bits", "ICacheResponse"}};
  fields["ICache_IO"] = {{"req", "ICReq"},
                         {"resp", "ICResp"},
                         {"perf", "FrontendPerfEvents"},
                         {"s1_paddr", bits(address)},
                         {"s1_kill", "U1"},
                         {"s2_kill", "U1"},
                         {"s2_prefetch", "U1"},
                         {"invalidate", "U1"}};
  auto addr = bits(integer("vaddrBitsExtended")),
       idx = bits(width(integer("nRasEntries")));
  fields["BoomRAS_IO"] = {{"read_idx", idx},
                          {"write_idx", idx},
                          {"write_valid", "U1"},
                          {"read_addr", addr},
                          {"write_addr", addr}};
  fields["BreakpointUnit_IO"] = {{"status", "MStatus"},
                                 {"bp", fields.at("BoomFrontendIO").at("bp")},
                                 {"ea", addr},
                                 {"pc", addr},
                                 {"mcontext", bits(integer("mcontextWidth"))},
                                 {"scontext", bits(integer("scontextWidth"))},
                                 {"debug_if", "U1"},
                                 {"xcpt_if", "U1"}};
  fields["ExpandedInstruction"] = {{"bits", "U32"}};
  fields["RVCExpander_IO"] = {
      {"in", "U32"}, {"rvc", "U1"}, {"out", "ExpandedInstruction"}};
  frontModules = {{"BranchPredictor", "BranchPredictor_RenamePorts"},
                  {"BoomRAS", "BoomRAS_IO"},
                  {"ITLB", "ITLB_IO"},
                  {"BreakpointUnit", "BreakpointUnit_IO"},
                  {"BranchDecode", "BranchDecode_RenamePorts"},
                  {"RVCExpander", "RVCExpander_IO"},
                  {"FetchBuffer", "FetchBuffer_RenamePorts"},
                  {"FetchTargetQueue", "FTQ_RenamePorts"}};
  for (string payload :
       {"FetchBundle", "BranchPredictionBundle", "BranchPredictionUpdate"}) {
    auto dec = "FrontDecoupled_" + payload;
    fields[dec] = {{"valid", "U1"}, {"bits", payload}, {"ready", "U1"}};
    fields["Queue_" + payload] = {{"enq", dec}, {"deq", dec}};
    fields["Arbiter_" + payload] = {{"in", vecOf(2, dec)}, {"out", dec}};
  }
  execute(nextStmt(body));
  Reader resetAlias{nextStmt(body)};
  resetAlias.need("val");
  auto alias = resetAlias.next().text;
  resetAlias.need("=");
  consume(resetAlias.code, {"outer", ".", sink, ".", "bundle"});
  vars[alias] = hw(reset, bits(address));
  Reader edge{nextStmt(body)};
  for (string w : {"implicit", "val", "edge", "=", "outer", ".", "masterNode",
                   ".", "edges", ".", "out"})
    edge.need(w);
  require(value(edge.need("(")).host() == 0, "unsupported cache edge");
  edge.done();
  auto end = find(body, "override");
  block(body.first(end));
  input.serial["BoomFrontend"] = 1;
}
V Run::frontInstance(Reader &ctor, const string &bind) {
  ctor.need("new");
  auto family = ctor.next().text;
  string type;
  if (family == "Queue" || family == "Arbiter") {
    auto args = split(ctor.need("("));
    require(args.size() >= 2, "bad queue parameters");
    Reader element{args[0]};
    element.need("new");
    auto payload = element.next().text;
    element.done();
    auto n = value(args[1]).count();
    bool pipe = false, flow = false;
    for (size_t j = 2; j < args.size(); ++j) {
      Reader setting{args[j]};
      auto key = setting.next().text;
      setting.need("=");
      if (key == "pipe")
        pipe = value(setting.code).host();
      else if (key == "flow")
        flow = value(setting.code).host();
      else
        reject("unknown Queue option");
    }
    type = family + "_" + payload;
    if (payload == "BranchPredictionUpdate")
      require(n == 2 && !flow && !pipe, "incompatible branch update queue");
    else
      require(family == "Queue" && n == 1 && pipe &&
                  (payload == "BranchPredictionBundle" ||
                   (payload == "FetchBundle" && !flow)),
              "incompatible prediction queue");
    family += to_string(n) + "_" + payload;
    if (payload == "BranchPredictionBundle" && !flow)
      family += "_Variant2";
  } else {
    if (family == "TLB") {
      auto args = split(ctor.need("("));
      require(args.size() == 3 && value(args[0]).host() &&
                  value(args[1]).count() == width(integer("fetchBytes")),
              "invalid frontend TLB");
      Reader cfg{args[2]};
      cfg.need("TLBConfig");
      auto pars = split(cfg.need("("));
      cfg.done();
      require(pars.size() == 2 &&
                  value(pars[0]).count() == integer("nTLBSets") &&
                  value(pars[1]).count() == integer("nTLBWays"),
              "incompatible frontend TLB geometry");
      family = "ITLB";
    } else if (family == "BreakpointUnit")
      require(value(ctor.need("(")).count() == integer("nBreakpoints"),
              "breakpoint count");
    if (!frontModules.contains(family))
      reject("unsupported frontend module " + family);
    type = frontModules.at(family);
  }
  ctor.done();
  auto name = fresh(bind);
  m().instantiate(name, family);
  if (!resetOverride.empty())
    m().cls.body.back() = name + ".reset := " + resetOverride;
  return V(V::Inst, name, type);
}

// Resolve an instantiated module's public data types without looking at its
// implementation. Preserve Bundle names on scalar/vector members so the
// interpreter can distinguish bulk connects from explicit Chisel connects.
V Run::coreInstance(Reader &ctor, Reader &tail, const string &sc,
                    const string &bind) {
  ctor.need("new");
  auto family = ctor.next().text;
  auto name = bind;
  std::map<string, V> attributes;
  if (family == "freechips") {
    for (string word : {".", "rocketchip", ".", "rocket", ".", "CSRFile"})
      ctor.need(word);
    Reader args{ctor.need("(")};
    for (string word : {"perfEvents", ",", "boomParams", ".", "customCSRs", ".",
                        "decls", ",", "roccCSRs", ".", "flatten"})
      args.need(word);
    args.done();
    family = "CSRFile";
  }
  string key = family;
  if (family == "MemExeUnit" || family == "ALUExeUnit" ||
      family == "UniqueExeUnit") {
    for (auto arg : split(ctor.need("("))) {
      Reader field{arg};
      auto k = field.next().text;
      field.need("=");
      attributes[k] = value(field.code);
    }
    attributes["nReaders"] = lookup(family + "Readers");
    if (family == "MemExeUnit")
      key = variant(family, 1 + attributes.at("hasAGen").host());
    if (family == "ALUExeUnit")
      key = variant(family, 1 + attributes.at("id").host());
  } else if (family == "Arbiter") {
    auto args = split(ctor.need("("));
    require(args.size() == 2, "arbiter arity");
    auto type = value(args[0]).data();
    int n = value(args[1]).count();
    key = "Arbiter" + to_string(n) + "_" +
          (type == "ExeUnitResp_2" ? "ExeUnitResp" : "UInt" + type.substr(1));
  } else if (family == "FullyPortedRF" || family == "BankedRF") {
    auto args = split(ctor.need("("));
    require(!args.empty(), "RF constructor");
    auto label = args.back().front().text;
    for (size_t j = 0; j + 1 < args.size(); ++j)
      value(args[j]);
    if (family == "BankedRF") {
      require(label == "\"Integer\"", "unknown banked file");
      key = variant(family, 2);
    } else {
      std::map<string, int> ids = {
          {"\"Predicate\"", 3}, {"\"Immediate\"", 4}, {"\"Branch\"", 5}};
      key = variant(family, ids.at(label));
    }
  } else if (family == "RenameStage" || family == "PredRenameStage" ||
             family == "ImmRenameStage" || family == "Rob" ||
             family == "BranchMaskGenerationLogic") {
    vector<int> args;
    for (auto arg : split(ctor.need("(")))
      args.push_back(value(arg).host());
    if (family == "RenameStage")
      key = variant(family, 1 + args.at(3));
    if (family == "Rob")
      attributes["numWakeupPorts"] = args.at(0);
  } else if (family != "CSRFile" && family != "FpPipeline" &&
             family != "DecodeUnit" && family != "BasicDispatcher")
    reject("unknown core module " + family);
  ctor.done();
  if (tail.take(".")) {
    tail.need("suggestName");
    Reader args{tail.need("(")};
    args.take("s");
    auto str = args.next().text;
    args.done();
    require(str.starts_with('"') && str.ends_with('"'), "suggestName string");
    name = str.substr(1, str.size() - 2);
    auto start = name.find("$"
                           "{");
    if (start != string::npos) {
      auto end = name.find('}', start);
      require(end != string::npos, "unterminated interpolation");
      name.replace(start, end - start + 1,
                   to_string(integer(name.substr(start + 2, end - start - 2))));
    }
  }
  return linkCore(name.empty() ? sc : name, key, attributes);
}
V Run::linkCore(const string &name, const string &key, const Vars &attributes) {
  auto type = "CoreInstance_" + key;
  if (!input.members.contains(type)) {
    require(input.p.classes.contains(key), "missing core module " + key);
    for (auto &port : linked->ports(key))
      input.members[type][port.name] = port.type;
    require(!input.members[type].empty(), "missing core module ports " + key);
  }
  auto inst = fresh(name);
  m().instantiate(inst, key);
  instanceParams[inst] = attributes;
  return V(V::Inst, inst, type);
}

void Run::performance(Code c) {
  Reader event{c};
  auto begin = [&](Reader &src, string cls) {
    for (string word :
         {"new", "freechips", ".", "rocketchip", ".", "rocket", "."})
      src.need(word);
    src.need(cls);
    auto args = src.need("(");
    src.done();
    return args;
  };
  Reader sets{begin(event, "EventSets")};
  sets.need("Seq");
  auto entries = split(sets.need("("));
  sets.done();
  for (auto src : entries) {
    Reader obj{src};
    auto args = split(begin(obj, "EventSet"));
    require(args.size() == 2, "bad EventSet");
    Reader fn{args[0]};
    Reader parameters{fn.need("(")};
    parameters.need("mask");
    parameters.need(",");
    parameters.need("hits");
    parameters.done();
    fn.need("=>");
    Reader seq{args[1]};
    seq.need("Seq");
    auto calls = split(seq.need("("));
    seq.done();
    vector<Code> bodies;
    for (auto call : calls) {
      if (call.empty())
        continue;
      Reader entry{call};
      Reader row{entry.need("(")};
      entry.done();
      require(row.next().text.starts_with('"'), "event name");
      row.need(",");
      Reader{row.need("(")}.done();
      row.need("=>");
      bodies.push_back(row.code);
    }
    auto hit = vecOf(bodies.size(), "U1");
    auto init = fresh("_hits_WIRE");
    m().def(init, "Wire(" + hit + ")");
    for (size_t i = 0; i < bodies.size(); ++i)
      m().assign(index(init, i), literal(0));
    auto name = fresh("hits");
    m().def(name, "Wire(" + hit + ")");
    m().assign(name, init);
    events.push_back({fn.code, bodies, hw(name, hit)});
  }
}
V Run::eventCheck(V sel, const string &sc) {
  int n = width(events.size());
  auto idx = extract(sel, n - 1, 0, sc, join(sc, "set"));
  auto mask = logic(">>", sel, integer("eventShift"), sc, join(sc, "mask"));
  auto old = vars;
  vector<V> result;
  for (auto &e : events) {
    auto target = join(sc, "sets");
    vector<V> values;
    for (auto call : e.calls)
      values.push_back(value(call, target));
    for (size_t j = 0; j < values.size(); ++j)
      m().assign(index(e.hits.name, j), values[j].ref());
    vars["mask"] = mask;
    vars["hits"] = concatenate(e.hits.values(), target, "");
    result.push_back(
        value(e.gate, target, target + "_" + to_string(result.size())));
  }
  vars = std::move(old);
  V z = result.front();
  for (int j = 1; j < (1 << n); ++j)
    z = mux(logic("===", idx, uintLit(j), sc),
            result[std::min(int(result.size()) - 1, j)], z, sc);
  return z;
}

void Run::coreBody(const Tree &t, const Boundary &boundary, const Value &tile,
                   Code execution) {
  auto &core = tile.at("core");
  tree = &t;
  coreValue = &core;
  LinkedTypes abi(input.p);
  linked = &abi;
  auto root = Code(factory.source.root);
  auto body = classBody(root, "BoomCore");
  vars["hartIdLen"] = int(boundary.hartIdBits ? boundary.hartIdBits : 10);
  vars["RM_SZ"] = 3;
  vars["decodeWidth"] = integer("coreWidth");
  vars["vaddrBits"] = integer("vaddrBitsExtended") - 1;
  vars["reset"] = hw("reset", "Reset");
  vars["clock"] = hw("clock", "Clock");
  vars["usingRoCC"] = 0;
  for (string key : {"enableALUSingleWideDispatch", "enableBPDHPMs"})
    vars[key] = int(core.at(key).asBool());
  vars["COMMIT_LOG_PRINTF"] = int(core.at("enableCommitLogPrintf").asBool());
  vars["BRANCH_PRINTF"] = int(core.at("enableBranchPrintf").asBool());
  for (string key : {"numIrfBanks", "numIrfReadPorts"})
    vars[key] = core.at(key).asInt();
  auto scalar = classBody(input.constants.root, "ScalarOpConstants");
  for (string id : {"B_J", "IS_SH", "PC_PLUS4", "CFI_BR", "CFI_JALR"})
    vars[id] = value(definition(scalar, id));
  for (string family : {"ALUExeUnit", "MemExeUnit", "UniqueExeUnit"})
    vars[family + "Readers"] =
        value(definition(classBody(execution, family), "nReaders", "def"));
  vars["issueParams"] = V(V::List);
  for (auto &q : core.at("issueParams").items) {
    V issue(V::Inst, "", "IssueParam");
    issue.i = q.at("iqType").asInt();
    vars["issueParams"].seq.push_back(issue);
    string prefix = issue.i == integer("IQ_ALU")   ? "alu"
                    : issue.i == integer("IQ_MEM") ? "mem"
                    : issue.i == integer("IQ_UNQ") ? "unq"
                                                   : "fp";
    vars[prefix + "IssueParam"] = issue;
  }
  auto lookupMethod = [&](Code src, string name, string id, int overload = 0) {
    for (size_t i = 0; i + 1 < src.size(); ++i)
      if (src[i].text == "def" && src[i + 1].text == name && overload-- == 0) {
        auto rest = src.subspan(i);
        input.functions[id] = nextStmt(rest);
        return;
      }
    reject("missing helper " + name);
  };
  for (string key : {"useCsrEvec", "useSamePC"})
    lookupMethod(objectBody(input.rob.source.root, "FlushTypes"), key, key);
  for (int j = 0; j < 3; ++j)
    lookupMethod(objectBody(input.util.root, "UpdateBrMask"), "apply",
                 "updateMask" + to_string(j), j);
  lookupMethod(objectBody(input.util.root, "GetNewBrMask"), "apply", "maskUInt",
               1);
  lookupMethod(body, "encodeVirtualAddress", "encodeVirtualAddress");
  auto &csr = input.load(t.rocket / "rocket/CSR.scala");
  auto &instructions = input.load(t.rocket / "rocket/Instructions.scala");
  auto &parameters = input.load(t.boom / "common/parameters.scala");

  lookupMethod(objectBody(csr.root, "CSR"), "maskCmd", "maskCmd");
  vars["SZ"] = lookup("CSR_SZ");
  vars["CSR_I"] = value(definition(objectBody(csr.root, "CSR"), "I", "def"));
  for (string key :
       {"breakpoint", "misaligned_load", "misaligned_store", "load_access",
        "store_access", "fetch_access", "load_page_fault", "store_page_fault",
        "fetch_page_fault"}) {
    auto expr = definition(objectBody(instructions.root, "Causes"), key);
    string raw;
    for (auto &x : expr)
      raw += x.text;
    vars["Causes_" + key] = int(std::stoul(raw, nullptr, 16));
  }
  auto custom = classBody(parameters.root, "BoomCustomCSRs");
  for (string id : {"enableOOO", "enableBPD"})
    input.functions[id] = definition(custom, id, "def");
  Scala eventsSrc(readSource(t.rocket / "rocket/Events.scala"));
  eventsSrc.seek("class EventSet");
  eventsSrc.seek("val hits = WireDefault(VecInit(Seq.fill(size)(false.B)))");
  eventsSrc.seek("hits := events.map(_._2()) gate(mask,hits.asUInt)");
  eventsSrc.seek("def maxEventSetIdBits =");
  vars["eventShift"] = number(eventsSrc.next());
  for (string type :
       {"BrUpdateInfo", "Wakeup", "BrResolutionInfo", "MStatus", "CSRDecodeIO",
        "ExeUnitResp_2", "TLBPTWIO", "SFenceReq"}) {
    auto &fields = input.members[type];
    fields.clear();
    for (auto &field : linked->fields(type))
      fields[field.name] = field.type;
  }
  Reader count{nextStmt(body)};
  for (string w :
       {"val", "nTotalRoCCCSRs", "=", "roccCSRs", ".", "flatten", ".", "size"})
    count.need(w);
  count.done();
  vars["nTotalRoCCCSRs"] = 0;
  Reader decl{nextStmt(body)};
  for (string w : {"val", "io", "=", "IO"})
    decl.need(w);
  Reader ctor{decl.need("(")};
  decl.done();
  for (string w :
       {"new", "freechips", ".", "rocketchip", ".", "tile", ".", "CoreBundle"})
    ctor.need(w);
  auto port = bundle(ctor.need("{"), "RenameCoreIO");
  ctor.done();
  Module local(input.p, "BoomCore", "BoomCore", "io", port);
  module = &local;
  vars["io"] = hw("io", port);
  block(body);
  input.serial["BoomCore"] = 1;
}

void Run::checkExceptions(Code &body) {
  Reader check{nextStmt(body)};
  check.need("def");
  check.need("checkExceptions");
  check.need("(");
  check.need("=");
  auto terms = split(check.need("("));
  check.done();
  require(terms.size() == 2, "expected priority selector");
  Reader any{terms.at(0)};
  any.need("x");
  any.need(".");
  any.need("map");
  Reader lambda{any.need("(")};
  lambda.need("_");
  lambda.need(".");
  lambda.need("_1");
  lambda.done();
  any.need(".");
  any.need("reduce");
  Reader opx{any.need("(")};
  any.done();
  opx.need("_");
  auto reduction = opx.next().text;
  opx.need("_");
  opx.done();
  Reader priority{terms[1]};
  priority.need("PriorityMux");
  Reader px{priority.need("(")};
  priority.done();
  px.need("x");
  px.done();
  Reader exc{nextStmt(body)};
  exc.need("val");
  Reader pair{exc.need("(")};
  auto valid = pair.next().text;
  pair.need(",");
  auto cause = pair.next().text;
  pair.done();
  exc.need("=");
  exc.need("checkExceptions");
  auto cases = value(exc.need("("));
  exc.done();
  vector<V> flags;
  for (auto &e : cases.seq)
    flags.push_back(e.at(0));
  vars[valid] = reduce(flags, reduction, "", valid);
  V z = cases.at(cases.size() - 1).at(1);
  for (int i = cases.size() - 2; i >= 0; --i)
    z = mux(flags[i], cases.at(i).at(1), z, "", i ? "" : cause);
  vars[cause] = z;
}

void Run::decodeUnit(const Tree &t, Code root, Code instructionRoot,
                     Code instructions) {
  auto tables = objectBody(root, "DecodeTables");
  auto scalar = classBody(input.constants.root, "ScalarOpConstants");
  auto isa = classBody(input.constants.root, "RISCVConstants");
  auto &alu = input.load(t.rocket / "rocket/ALU.scala");
  auto &op = input.load(t.rocket / "rocket/Consts.scala");
  auto &csr = input.load(t.rocket / "rocket/CSR.scala");
  auto &fpu = input.load(t.rocket / "tile/FPU.scala");

  auto csrDefs = objectBody(csr.root, "CSR");
  auto load = [&](Code c, string kind, string pre) {
    for (size_t i = 0; i + 2 < c.size(); ++i) {
      auto name = c[i + 1].text;
      if (c[i].text != kind || !name.starts_with(pre) || c[i + 2].text != "=")
        continue;
      auto decl = c.subspan(i);
      auto line = nextStmt(decl);
      vars[name] = value(line.subspan(3));
    }
  };
  for (string key : {"B_J", "IS_F3", "IS_SH", "RT_ZERO", "RT_X"})
    vars[key] = value(definition(scalar, key));
  for (string key : {"FC_", "OP1_", "OP2_"})
    load(scalar, "val", key);
  for (string key : {"RS2_MSB", "RS2_LSB", "RS3_MSB", "RS3_LSB"})
    vars[key] = value(definition(isa, key));
  load(objectBody(alu.root, "ALU"), "def", "FN_");
  load(classBody(op.root, "MemoryOpConstants"), "def", "M_");
  load(classBody(op.root, "ScalarOpConstants"), "def", "DW_");
  load(tables, "def", "FN_");
  load(tables, "def", "FCOH_");
  vars["xpr64"] = value(definition(tables, "xpr64", "def"));
  vars["SZ"] = lookup("CSR_SZ");
  vars["SZ_ALU_FN"] = lookup("ALU_SZ_ALU_FN");
  for (string key : {"N", "X", "R", "I", "W", "S", "C"})
    vars["CSR_" + key] = value(definition(csrDefs, key, "def"));
  vars["CSR_debugTriggerCause"] =
      value(definition(csrDefs, "debugIntCause", "def"));
  vars["FPConstants_RM_SZ"] =
      value(definition(objectBody(fpu.root, "FPConstants"), "RM_SZ"));
  for (string key : {"breakpoint", "illegal_instruction", "fetch_access",
                     "fetch_page_fault"}) {
    auto code = definition(objectBody(instructionRoot, "Causes"), key);
    string raw;
    for (auto &token : code)
      raw += token.text;
    require(raw.starts_with("0x") && raw.size() < 9, "bad cause number");
    vars["Causes_" + key] = int(std::stoul(raw, nullptr, 16));
  }
  vars["fLen"] = value(definition(tables, "fLen"));
  auto low = value(definition(tables, "minFLen")).host();
  require(low == 32 && integer("fLen") == 64,
          "expected S and D floating point modes");
  vars["S"] = uintLit(0);
  vars["D"] = uintLit(1);
  input.members["MStatus"] = {{"isa", "U32"}};
  input.members["CSRDecodeIO"] = {{"inst", "U32"}};
  for (string key : {"fp_illegal", "rocc_illegal", "read_illegal",
                     "write_illegal", "system_illegal", "write_flush"})
    input.members["CSRDecodeIO"][key] = "U1";
  auto body = classBody(root, "DecodeUnit");
  Reader decl{nextStmt(body)};
  decl.need("val");
  decl.need("io");
  decl.need("=");
  decl.need("IO");
  Reader obj{decl.need("(")};
  decl.done();
  obj.need("new");
  obj.need("DecodeUnitIo");
  obj.done();
  auto port = bundle(classBody(root, "DecodeUnitIo"), "RenameDecodeUnitIo");
  Module local(input.p, "DecodeUnit", "DecodeUnit", "io", port);
  module = &local;
  names.clear();
  allocated.clear();
  sourceNames.clear();
  vars["io"] = hw("io", port);
  while (!body.empty() && !(body.size() > 1 && body[1].text == "decode_table"))
    execute(nextStmt(body));
  Reader init{nextStmt(body)};
  init.need("val");
  init.need("decode_table");
  init.need("=");
  Reader expr{init.need("(")};
  init.done();
  auto constants = [&](Code c) {
    Reader list{c};
    list.need("List");
    auto args = split(list.need("("));
    list.done();
    vector<string> result;
    for (auto a : args) {
      V v;
      if (a[0].text == "fc2oh" || a[0].text == "DC") {
        auto key = a[0].text;
        Reader app{a};
        app.need(key);
        auto x = value(app.need("("));
        app.done();
        auto fn = definition(tables, key, "def");
        vars[key == "DC" ? "i" : "fc"] = x;
        v = value(fn);
      } else
        v = value(a);
      if (v.kind == V::Pattern)
        result.push_back(v.name);
      else {
        auto n = number(v.ref().substr(0, v.ref().find('.')));
        require(v.width() < 31 && n < (1 << v.width()), "invalid decode field");
        string s;
        for (int j = v.width() - 1; j >= 0; --j)
          s += char('0' + ((n >> j) & 1));
        result.push_back(s);
      }
    }
    return result;
  };
  auto start = find(tables, "decode_default");
  require(start != tables.size(), "missing default");
  auto def = tables.subspan(start);
  auto defaultExpr = nextStmt(def);
  auto defaults = constants(defaultExpr.subspan(find(defaultExpr, "=") + 1));
  vector<size_t> widths;
  for (auto &s : defaults)
    widths.push_back(s.size());
  std::map<string, vector<string>> rows;
  while (!expr.code.empty()) {
    if (expr.is("(")) {
      Reader gate{expr.need("(")};
      gate.need("if");
      Reader flag{gate.need("(")};
      flag.need("usingRoCC");
      flag.done();
      gate.need("DecodeTables");
      gate.need(".");
      gate.need("RoCC_table");
      gate.need("else");
      gate.need("Nil");
      gate.done();
    } else {
      expr.need("DecodeTables");
      expr.need(".");
      auto key = expr.next().text;
      Reader table{definition(tables, key, "def")};
      table.need("Seq");
      auto entries = split(table.need("("));
      table.done();
      for (auto row : entries) {
        Reader pair{row};
        auto symbol = pair.next().text;
        pair.need("->");
        auto pat = value(definition(instructions, symbol, "def"));
        vars[symbol] = pat;
        auto bits = constants(pair.code);
        require(bits.size() == widths.size(), "decode row size");
        for (size_t j = 0; j < bits.size(); ++j)
          widths[j] = std::max(widths[j], bits[j].size());
        require(rows.emplace(pat.name, std::move(bits)).second,
                "duplicate instruction");
      }
    }
    if (!expr.code.empty())
      expr.need("++");
  }
  auto flatten = [&](const vector<string> &row) {
    string s;
    for (size_t i = 0; i < row.size(); ++i) {
      auto pad = widths.at(i) - row[i].size();
      require(!pad || row[i].find('?') == string::npos,
              "narrow don't-care pattern");
      s += string(pad, '0') + row[i];
    }
    return s;
  };
  std::map<string, string> mapping;
  for (auto &[key, row] : rows)
    mapping.emplace(key, flatten(row));
  while (!body.empty() && !(body.size() > 1 && body[1].text == "cs"))
    execute(nextStmt(body));
  Reader ctrl{nextStmt(body)};
  ctrl.need("val");
  ctrl.need("cs");
  ctrl.need("=");
  ctrl.need("Wire");
  Reader wire{ctrl.need("(")};
  wire.need("new");
  wire.need("CtrlSigs");
  Reader{wire.need("(")}.done();
  wire.done();
  ctrl.need(".");
  ctrl.need("decode");
  Reader args{ctrl.need("(")};
  ctrl.done();
  auto inputName = args.next().text;
  args.need(",");
  args.need("decode_table");
  args.done();
  auto cs = classBody(root, "CtrlSigs");
  auto fields = cs.first(find(cs, "def"));
  auto ctrlType = bundle(fields, "RenameCtrlSigs");
  local.def("cs", "Wire(" + ctrlType + ")");
  vars["cs"] = hw("cs", ctrlType);
  auto fn = definition(cs, "decode", "def");
  Reader method{fn};
  Code decode = method.need("{");
  method.done();
  Reader initDecoder{nextStmt(decode)};
  for (string word : {"val", "decoder", "=", "freechips", ".", "rocketchip",
                      ".", "rocket", ".", "DecodeLogic"})
    initDecoder.need(word);
  Reader logic{initDecoder.need("(")};
  initDecoder.done();
  for (string word :
       {"inst", ",", "DecodeTables", ".", "decode_default", ",", "table"})
    logic.need(word);
  logic.done();
  auto result = pla("cs_decoder", lookup(inputName),
                    minimize(mapping, flatten(defaults)));
  int offset = result.width();
  V decoder(V::List);
  for (size_t i = 0; i < widths.size(); ++i) {
    auto upper = offset - 1;
    offset -= widths[i];
    decoder.seq.push_back(extract(result, upper, offset, "cs_decoder",
                                  "cs_decoder_" + to_string(i)));
  }
  auto saved = vars;
  vars["decoder"] = decoder;
  for (auto &[key, _] : input.members.at(ctrlType))
    vars[key] = member(lookup("cs"), key, "", "");
  block(decode.first(decode.size() - 1));
  require(decode.back().text == "this", "invalid decoder return");
  vars = std::move(saved);
  while (!body.empty() && body[0].text != "def")
    block(nextStmt(body));
  checkExceptions(body);
  block(body);
  native::expandPLA(local.cls.body);
}

string Inputs::build(const string &family, const vector<V> &args) {
  auto &f = file(family);
  auto key = variant(family, ++serial[family]);
  if (!p.classes.contains(key))
    reject("unavailable rename specialization " + key);
  Run r(*this, f);
  auto bindArgs = [&](Reader &decl, const vector<V> &actual) {
    auto formals = split(decl.need("("));
    if (formals.size() != actual.size())
      reject("wrong constructor arity for " + family);
    for (size_t i = 0; i < formals.size(); ++i) {
      Reader param{formals[i]};
      param.take("val");
      auto name = param.next().text;
      param.need(":");
      if (!param.take("Int"))
        param.need("Boolean");
      param.done();
      actual[i].host();
      r.vars[name] = actual[i];
    }
    decl.need("(");
    decl.need("extends");
  };
  Reader cls{classDecl(f.source.root, family)};
  bindArgs(cls, args);
  Code body, parent;
  auto base = cls.next().text;
  if (base != "BoomModule") {
    if (base != "AbstractRenameStage" && base != "AbstractRenameFreeList")
      reject("unsupported base " + base);
    vector<V> ctor;
    for (auto arg : split(cls.need("(")))
      ctor.push_back(r.value(arg));
    if (cls.take("(")) {
    }
    Reader super{classDecl(f.source.root, base)};
    bindArgs(super, ctor);
    super.need("BoomModule");
    parent = super.need("{");
    body = cls.need("{");
  } else
    parent = cls.need("{");
  // During superclass initialization Scala fields declared in the subclass
  // still have their JVM-language defaults. Virtual methods are dispatched.
  if (family == "RenameStage")
    r.vars["int"] = 0;
  string io;
  while (!parent.empty()) {
    auto line = nextStmt(parent);
    if (line.size() > 1 && line[0].text == "val" && line[1].text == "io") {
      Reader decl{line};
      decl.need("val");
      decl.need("io");
      decl.need("=");
      decl.need("IO");
      Reader obj{decl.need("(")};
      decl.done();
      obj.need("new");
      if (obj.take("BoomBundle")) {
        obj.need("(");
        obj.need("(");
      } else
        obj.need("Bundle");
      io = r.bundle(obj.need("{"), key + "_RenamePorts");
      obj.done();
      break;
    }
    r.execute(line[0].text == "private" ? line.subspan(1) : line);
  }
  if (io.empty())
    reject("missing IO for " + family);
  Module module(p, key, family, "io", io);
  r.module = &module;
  r.vars["io"] = hw("io", io);
  // Scala permits a concrete implementation of an abstract method with
  // or without "override". Resolve it before the superclass calls it.
  if (base == "AbstractRenameStage") {
    while (!parent.empty() && parent.front().text != "def")
      r.execute(nextStmt(parent));
    r.bypass = nextStmt(parent);
    require(r.bypass.size() > 1 && r.bypass[1].text == "BypassAllocations",
            "unexpected abstract rename method");
    auto sub = body;
    while (!sub.empty()) {
      auto line = nextStmt(sub);
      if (line[0].text == "override")
        line = line.subspan(1);
      if (line.size() > 1 && line[0].text == "def" &&
          line[1].text == "BypassAllocations") {
        r.bypass = line;
        break;
      }
    }
  } else if (!parent.empty() && parent[0].text == "def") {
    r.bypass = nextStmt(parent);
  }
  r.block(parent);
  while (!body.empty()) {
    auto line = nextStmt(body);
    if (base == "AbstractRenameStage" && line.front().text == "override")
      line = line.subspan(1);
    if (!r.bypass.empty() && line.data() == r.bypass.data())
      continue;
    try {
      r.execute(line[0].text == "private" ? line.subspan(1) : line);
    } catch (const std::exception &e) {
      throw std::runtime_error(filename(f) + ":" + to_string(line[0].line) +
                               " " + e.what());
    }
  }
  return key;
}
} // namespace
void buildDCache(Program &p, const Tree &t, const Boundary &boundary,
                 const Value &tile) {
  Inputs in(p, t);
  elab::Factory f(p, t.boom / "lsu/dcache.scala");
  in.dcacheSource = &f;
  Run run(in, f);
  run.dcache(t, boundary, tile);
}
#include "rocket_cache.inc"

void renameClasses(std::set<string> &out, const Boundary &) {
  for (auto &[family, n] : counts)
    for (int i = 1; i <= n; ++i)
      out.insert(elab::variant(family, i));
}
static Run fetchParameters(Inputs &in, Code params) {
  auto &vars = in.shared;
  Run init(in, in.fetch);
  auto banks = definition(params, "nBanks");
  Reader b{banks};
  b.need("if");
  Reader cond{b.need("(")};
  cond.need("cacheParams");
  cond.need(".");
  cond.need("fetchBytes");
  cond.need("<=");
  bool small = vars.at("fetchBytes").count() <= init.value(cond.code).count();
  auto one = number(b.next().text);
  b.need("else");
  auto two = number(b.next().text);
  b.done();
  vars["nBanks"] = small ? one : two;
  Run fetch(in, in.fetch);
  for (string key : {"bankWidth", "bankBytes"})
    fetch.vars[key] = fetch.value(definition(params, key));
  in.functions["bankAlign"] = definition(params, "bankAlign", "def");
  return fetch;
}

static void fetchAndDecode(Inputs &in, const Tree &t, Run &fetch,
                           vector<rename_decode::Case> *proofs) {
  auto &p = in.p;
  auto fetchBody = classBody(in.fetch.source.root, "FetchBuffer");
  fetch.execute(nextStmt(fetchBody));
  Reader io{nextStmt(fetchBody)};
  io.need("val");
  io.need("io");
  io.need("=");
  io.need("IO");
  Reader obj{io.need("(")};
  io.done();
  obj.need("new");
  obj.need("BoomBundle");
  auto port = fetch.bundle(obj.need("{"), "FetchBuffer_RenamePorts");
  obj.done();
  Module module(p, "FetchBuffer", "FetchBuffer", "io", port);
  fetch.module = &module;
  fetch.vars["io"] = hw("io", port);
  fetch.vars["reset"] = hw("reset", "Reset");
  fetch.block(fetchBody);
  in.serial["FetchBuffer"] = 1;
  Run branch(in, in.stage);
  branch.proofs = proofs;
  branch.branchDecode(t);
}

static Run queueParameters(Inputs &in, Run &fetch, Code scalar, Code history,
                           Code params) {
  Run queue(in, in.ftq);
  queue.vars = fetch.vars;
  queue.vars["blockOffBits"] = width(queue.integer("icBlockBytes"));
  queue.vars["numChunks"] =
      queue.integer("icBlockBytes") / queue.integer("bankBytes");
  for (string key : {"CFI_JAL", "CFI_JALR"})
    queue.vars[key] = queue.value(definition(scalar, key));
  for (auto src : {history, params}) {
    for (size_t i = 0; i + 2 < src.size(); ++i)
      if (src[i].text == "def") {
        auto key = src[i + 1].text;
        if (key == "update" || key == "histories" ||
            key == "mayNotBeDualBanked" || key == "isLastBankInBlock")
          in.functions[key] = src.subspan(i);
      }
  }
  in.functions["bank"] = definition(params, "bank", "def");
  return queue;
}
static void fetchQueue(Inputs &in, Run &queue, bool v3 = false) {
  auto ftq = classBody(in.ftq.source.root, "FetchTargetQueue");
  queue.execute(nextStmt(ftq));
  Reader idx{nextStmt(ftq)};
  idx.need("private");
  queue.execute(idx.code);
  Reader ioDef{nextStmt(ftq)};
  ioDef.need("val");
  ioDef.need("io");
  ioDef.need("=");
  ioDef.need("IO");
  Reader bundle{ioDef.need("(")};
  ioDef.done();
  bundle.need("new");
  bundle.need("BoomBundle");
  auto fields = bundle.need("{");
  auto queuePort =
      v3 ? string("Bundle_33") : queue.bundle(fields, "FTQ_RenamePorts");
  bundle.done();
  Module q(in.p, "FetchTargetQueue", "FetchTargetQueue", "io", queuePort);
  queue.module = &q;
  queue.vars["io"] = hw("io", queuePort);
  queue.block(ftq);
  in.serial["FetchTargetQueue"] = 1;
}
#include "boom3.inc"
void buildRename(Program &p, const Tree &t, const Boundary &boundary,
                 const Value &tile, vector<rename_decode::Case> *proofs,
                 const std::function<void()> &linkChildren) {
  using namespace elab;
  Inputs in(p, t);
  auto &core = tile.at("core");
  auto &vars = in.shared;
  if (t.boom.filename() == "v3") {
    LinkedTypes types(p);
    for (auto &[name, _] : p.bundles)
      for (auto &field : types.fields(name)) {
        in.members[name][field.name] = field.type;
        in.order[name].push_back(field.name);
      }
    vars["maxBrCount"] = core.at("maxBrCount").asInt();
    vars["coreWidth"] = core.at("decodeWidth").asInt();
    vars["usingFPU"] = int(!core.at("fpu").fields.empty());
    Run constants(in, in.stage);
    Source parameters(t.boom / "common/parameters.scala");
    auto parametersBody = classBody(parameters.root, "HasBoomCoreParameters");
    for (string id : {"logicalRegCount", "lregSz", "brTagSz"})
      vars[id] = constants.vars[id] =
          constants.value(definition(parametersBody, id));
    vars["vaddrBitsExtended"] = 13 + 9 * core.at("pgLevels").asInt();
    vars["fetchBytes"] = tile.at("icache").at("fetchBytes").asInt();
    vars["icBlockBytes"] = tile.at("icache").at("blockBytes").asInt();
    for (string id : {"fetchWidth", "numFetchBufferEntries", "xLen"})
      vars[id] = core.at(id).asInt();
    vars["enableSFBOpt"] = int(core.at("enableSFBOpt").asBool());
    auto scalar = classBody(in.constants.root, "ScalarOpConstants");
    vars["CFI_SZ"] = constants.value(definition(scalar, "CFI_SZ"));
    auto frontendParams =
        classBody(in.front.source.root, "HasBoomFrontendParameters");
    Run fetch = fetchParameters(in, frontendParams);
    fetchAndDecode(in, t, fetch, proofs);
    vars["bankBytes"] = fetch.integer("bankBytes");
    for (string key : {"bpdMaxMetaLength", "globalHistoryLength",
                       "localHistoryNSets", "localHistoryLength"})
      fetch.vars[key] = core.at(key).asInt();
    fetch.vars["ftqSz"] = core.at("ftq").at("nEntries").asInt();
    fetch.vars["nRasEntries"] = std::max(2, core.at("numRasEntries").asInt());
    fetch.vars["useLHist"] = int(fetch.integer("localHistoryNSets") > 1 &&
                                 fetch.integer("localHistoryLength") > 1);
    auto history = classBody(in.front.source.root, "GlobalHistory");
    Run queue = queueParameters(in, fetch, scalar, history, frontendParams);
    fetchQueue(in, queue, true);
    buildV3Opcodes(in, t, core);
    for (string id : {"RT_FIX", "RT_FLT"})
      vars[id] = constants.value(definition(scalar, id));
    vars["ftqSz"] = core.at("ftq").at("nEntries").asInt();
    for (string id : {"Int", "Fp"})
      vars["num" + id + "PhysRegs"] =
          core.at("num" + id + "PhysRegisters").asInt();
    // Decode the actual wakeup Vec lengths at the issue and FPU boundaries.
    auto wakeups = [&](string name, string field) {
      for (auto &port : types.ports(name))
        if (port.name == "io")
          return hw(field, in.members.at(port.type).at(field)).size();
      reject("missing wakeup channel for " + name);
    };
    vars["numIntRenameWakeupPorts"] =
        wakeups("IssueUnitCollapsing_Variant2", "wakeup_ports");
    vars["numFpWakeupPorts"] = wakeups("FpPipeline", "wakeups");
    Run stage(in, in.stage);
    auto cpu = classBody(in.cpu.source.root, "BoomCore");
    for (string name : {"rename_stage", "fp_rename_stage", "pred_rename_stage"})
      stage.vars[name] = stage.value(definition(cpu, name));
    return;
  }
  for (string id : {"enableSuperscalarSnapshots", "enableSFBOpt",
                    "enableBankedFPFreelist", "enableColumnALUIssue"})
    vars[id] = int(core.at(id).asBool());
  vars["coreWidth"] = core.at("decodeWidth").asInt();
  vars["lsuWidth"] = core.at("lsuWidth").asInt();
  for (string id : {"Int", "Fp", "Imm"})
    vars["num" + id + "PhysRegs"] =
        core.at("num" + id + "PhysRegisters").asInt();
  vars["ftqSz"] = core.at("ftq").at("nEntries").asInt();
  vars["maxBrCount"] = core.at("maxBrCount").asInt();
  vars["usingFPU"] = int(core.at("fpu").type != "None");
  Run init(in, in.stage);
  auto scalar = classBody(in.constants.root, "ScalarOpConstants");
  for (string name :
       {"B_NE",   "B_EQ",   "B_GE",   "B_GEU",  "B_LT",   "B_LTU", "B_N",
        "B_JR",   "IS_N",   "IS_S",   "IS_U",   "IS_B",   "IS_I",  "IS_J",
        "RT_FIX", "RT_FLT", "IQ_ALU", "IQ_MEM", "IQ_UNQ", "IQ_FP"})
    vars[name] = init.value(definition(scalar, name));
  vars["LONGEST_IMM_SZ"] = init.value(definition(
      classBody(in.constants.root, "RISCVConstants"), "LONGEST_IMM_SZ"));
  for (auto &q : core.at("issueParams").items) {
    int id = q.at("iqType").asInt();
    for (string kind : {"ALU", "MEM", "FP"})
      if (id == vars.at("IQ_" + kind).host())
        vars[kind == "ALU"   ? "aluWidth"
             : kind == "MEM" ? "memWidth"
                             : "fpWidth"] = q.at("issueWidth").asInt();
  }
  auto alu = vars.at("aluWidth").count();
  vars["enableColumnALUWrites"] =
      int(vars.at("enableColumnALUIssue").host() &&
          std::has_single_bit(unsigned(alu)) && alu > 1);
  vars["brTagSz"] = width(vars.at("maxBrCount").count());
  vars["lregSz"] = width(vars.at("usingFPU").host() ? 64 : 32);
  vars["immPregSz"] = width(vars.at("numImmPhysRegs").count());
  int preg = width(std::max(vars.at("numIntPhysRegs").count(),
                            vars.at("numFpPhysRegs").count()));
  for (string key : {"IQ_SZ", "FC_SZ", "CFI_SZ", "BSRC_SZ"})
    vars[key] = init.value(definition(scalar, key));
  vars["xLen"] = core.at("xLen").asInt();
  vars["vaddrBitsExtended"] = 13 + 9 * core.at("pgLevels").asInt();
  vars["coreMaxAddrBits"] = vars.at("vaddrBitsExtended");
  vars["numRxqEntries"] = core.at("numRXQEntries").asInt();
  for (string key :
       {"fetchWidth", "numFetchBufferEntries", "localHistoryLength"})
    vars[key] = core.at(key).asInt();
  auto &icache = tile.at("icache");
  vars["icBlockBytes"] = icache.at("blockBytes").asInt();
  vars["fetchBytes"] = icache.at("fetchBytes").asInt();
  vars["maxPregSz"] = preg;
  vars["ldqAddrSz"] = width(core.at("numLdqEntries").asInt());
  vars["stqAddrSz"] = width(core.at("numStqEntries").asInt());
  int lanes = vars.at("coreWidth").count();
  if (!lanes)
    reject("zero width");
  vars["robAddrSz"] =
      width(core.at("numRobEntries").asInt() / lanes) + width(lanes);
  for (string key : {"OP1_X", "OP2_X"}) {
    Reader pat{definition(scalar, key)};
    pat.need("BitPat");
    Reader arg{pat.need("(")};
    pat.done();
    auto literal = arg.next().text;
    arg.done();
    vars[key] = hw(key, bits(literal.size() - 3));
  }
  auto readWidth = [&](string file, string key, string object = "") {
    Scala s(readSource(t.rocket / "rocket" / file));
    if (!object.empty())
      s.seek("object " + object + " {");
    s.seek("val " + key + " =");
    return number(s.next());
  };
  vars["M_SZ"] = readWidth("Consts.scala", "M_SZ");
  vars["CSR_SZ"] = readWidth("CSR.scala", "SZ", "CSR");
  vars["ALU_SZ_ALU_FN"] = readWidth("ALU.scala", "SZ_ALU_FN");
  auto &frontend = in.front.source;
  auto &rocketFpu = in.load(t.rocket / "tile/FPU.scala");

  auto params = classBody(frontend.root, "HasBoomFrontendParameters");
  Run fetch = fetchParameters(in, params);
  fetch.bundle(classBody(rocketFpu.root, "HasFPUCtrlSigs"), "FPUCtrlSigs");
  for (string key :
       {"bpdMaxMetaLength", "globalHistoryLength", "localHistoryNSets"})
    fetch.vars[key] = core.at(key).asInt();
  fetch.vars["nRasEntries"] = std::max(2, core.at("numRasEntries").asInt());
  fetch.vars["useLHist"] = int(fetch.integer("localHistoryNSets") > 1 &&
                               fetch.integer("localHistoryLength") > 1);
  auto history = classBody(frontend.root, "GlobalHistory");
  fetch.bundle(history.first(find(history, "def")), "GlobalHistory");
  auto micro = classBody(in.micro.root, "MicroOp");
  vector<Node> fields;
  for (size_t i = 0; i < micro.size(); ++i) {
    if (micro[i].text != "val")
      continue;
    auto rest = micro.subspan(i);
    auto line = nextStmt(rest);
    fields.insert(fields.end(), line.begin(), line.end());
    i += line.size() - 1;
  }
  fetch.bundle(fields, "MicroOp");
  auto &uop = in.members.at("MicroOp");
  fetch.bundle(classBody(frontend.root, "FetchBundle"), "FetchBundle");
  fetch.bundle(classBody(in.fetch.source.root, "FetchBufferResp"),
               "FetchBufferResp");
  fetchAndDecode(in, t, fetch, proofs);
  in.serial["BranchDecode"] = 1;
  in.serial["DecodeUnit"] = 1;
  in.members["Wakeup"] = {
      {"uop", "MicroOp"}, {"speculative_mask", bits(alu)}, {"rebusy", "U1"}};
  in.members["BrUpdateInfo"] = {{"b1", "Br1"}, {"b2", "Br2"}};
  in.members["Br1"] = {{"resolve_mask", uop["br_mask"]}};
  in.members["Br2"] = {{"uop", "MicroOp"}, {"mispredict", "U1"}};
  in.members["Br2"]["taken"] = "U1";
  Run queue = queueParameters(in, fetch, scalar, history, params);
  Source predictor(t.boom / "ifu/bpd/predictor.scala");
  auto bpu = classBody(predictor.root, "BranchPredictionUpdate");
  vector<Node> bpFields;
  while (!bpu.empty()) {
    auto field = nextStmt(bpu);
    if (field[0].text == "val")
      bpFields.insert(bpFields.end(), field.begin(), field.end());
    else if (field[0].text != "def")
      reject("unsupported BranchPredictionUpdate statement");
  }
  queue.bundle(bpFields, "BranchPredictionUpdate");
  for (string key : {"FTQBundle", "FTQInfo"})
    queue.bundle(classBody(in.ftq.source.root, key), key);
  Run front(in, in.front);
  front.vars = queue.vars;
  fetchQueue(in, queue);
  front.frontend(t, boundary, tile, predictor.root);
  Source fp(t.boom / "exu/fp-pipeline.scala");
  auto &cpu = in.cpu.source;
  auto fpBody = classBody(fp.root, "FpPipeline"),
       top = classBody(cpu.root, "BoomCore");
  Run ctor(in, in.stage);
  ctor.vars["numLlPorts"] = ctor.value(definition(fpBody, "numLlPorts"));
  in.members["IssueParams"] = {{"issueWidth", "U1"}};
  auto wake = definition(fpBody, "numWakeupPorts");
  Reader wakeExpr{wake};
  wakeExpr.need("fpIssueParams");
  wakeExpr.need(".");
  wakeExpr.need("issueWidth");
  wakeExpr.need("+");
  int nfp = vars.at("fpWidth").count() + ctor.value(wakeExpr.code).count();
  in.members["FpPipeline"] = {{"wakeups", vecOf(nfp, "Wakeup")}};
  ctor.vars["fp_pipeline"] = V(V::Inst, "fp_pipeline", "FpPipeline");
  for (string name :
       {"numIntWakeups", "numFpWakeupPorts", "numImmReaders", "rename_stage",
        "fp_rename_stage", "pred_rename_stage", "imm_rename_stage"})
    ctor.vars[name] = ctor.value(definition(top, name), name, name);
  Run rob(in, in.rob);
  rob.vars = ctor.vars;
  rob.vars["retireWidth"] = lanes;
  rob.vars["numRobEntries"] = core.at("numRobEntries").asInt();
  rob.vars["numRobRows"] = rob.integer("numRobEntries") / lanes;
  rob.vars["trace"] = int(core.at("trace").asBool());
  rob.vars["enableFastPNR"] = int(core.at("enableFastPNR").asBool());
  rob.vars["numIrfWritePorts"] = rob.value(definition(top, "numIrfWritePorts"));
  rob.vars["fLen"] = core.at("fpu").at("fLen").asInt();
  rob.vars["FLAGS_SZ"] = rob.value(
      definition(objectBody(rocketFpu.root, "FPConstants"), "FLAGS_SZ"));
  rob.vars["BSRC_C"] = rob.value(definition(scalar, "BSRC_C"));
  rob.vars["RT_X"] = rob.value(definition(scalar, "RT_X"));
  for (string key :
       {"MINI_EXCEPTION_MEM_ORDERING", "MINI_EXCEPTION_CSR_REPLAY"})
    rob.vars[key] = rob.value(
        definition(classBody(in.constants.root, "ExcCauseConstants"), key));
  in.members["Br1"]["mispredict_mask"] = uop.at("br_mask");
  Reader instance{definition(top, "rob")};
  instance.need("Module");
  Reader moduleExpr{instance.need("(")};
  instance.done();
  moduleExpr.need("new");
  moduleExpr.need("Rob");
  auto robArgs = split(moduleExpr.need("("));
  moduleExpr.done();
  require(robArgs.size() == 2, "ROB constructor");
  rob.vars["numWakeupPorts"] = rob.value(robArgs[0]);
  rob.vars["usingTrace"] = rob.value(robArgs[1]);
  auto flush = objectBody(in.rob.source.root, "FlushTypes");
  for (string key : {"SZ", "none", "xcpt", "eret", "refetch", "next"})
    rob.vars[key] = rob.value(definition(flush, key, "def"));
  for (size_t j = 0; j + 1 < flush.size(); ++j)
    if (flush[j].text == "def" && flush[j + 1].text == "getType")
      in.functions["getType"] = flush.subspan(j);
  auto &instructions = in.load(t.rocket / "rocket/Instructions.scala");

  int maxCause = 0;
  auto causes = objectBody(instructions.root, "Causes");
  for (size_t i = 0; i + 3 < causes.size(); ++i) {
    if (causes[i].text != "val" || causes[i + 2].text != "=")
      continue;
    if (causes[i + 1].text == "all")
      break;
    auto expr = definition(causes, causes[i + 1].text);
    string raw;
    for (auto &x : expr)
      raw += x.text;
    if (raw.starts_with("0x"))
      maxCause = std::max(maxCause, int(std::stoul(raw, nullptr, 16)));
  }
  rob.vars["maxCause"] = maxCause;
  Source execution(t.boom / "exu/execution-units/execution-unit.scala");
  auto base = classBody(in.micro.root, "HasBoomUOP"),
       derived = classBody(execution.root, "ExeUnitResp");
  vector<Node> payload(base.begin(), base.end());
  payload.insert(payload.end(), derived.begin(), derived.end());
  rob.vars["dataWidth"] =
      std::max(rob.integer("xLen"), rob.integer("fLen") + 1);
  rob.bundle(payload, "ExeUnitResp");
  for (string cls : {"Exception", "CommitSignals", "CommitExceptionSignals"})
    rob.bundle(classBody(in.rob.source.root, cls), cls);
  auto body = classBody(in.rob.source.root, "Rob");
  Reader ioRob{nextStmt(body)};
  for (string w : {"val", "io", "=", "IO"})
    ioRob.need(w);
  Reader arg{ioRob.need("(")};
  ioRob.done();
  arg.need("new");
  arg.need("RobIo");
  rob.vars["numWakeupPorts"] = rob.value(arg.need("("));
  arg.done();
  auto robPort =
      rob.bundle(classBody(in.rob.source.root, "RobIo"), "RenameRobIo");
  Module rm(p, "Rob", "Rob", "io", robPort);
  rob.module = &rm;
  rob.vars["io"] = hw("io", robPort);
  auto state = nextStmt(body);
  Reader st{state};
  st.need("val");
  vector<string> symbols;
  while (!st.take("Nil")) {
    symbols.push_back(st.next().text);
    if (!st.take("::")) {
      st.need(":");
      st.need(":");
    }
  }
  st.need("=");
  st.need("Enum");
  auto count = rob.value(st.need("(")).count();
  st.done();
  require(count == int(symbols.size()), "ROB enumeration size");
  for (int j = 0; j < count; ++j)
    rob.vars[symbols[j]] = uintLit(j, width(count));
  auto end = find(body, "override");
  rob.block(body.first(end));
  in.serial["Rob"] = 1;
  Run cpuRun(in, in.cpu);
  cpuRun.vars = rob.vars;
  for (string k : {"bankWidth", "bankBytes", "numChunks", "blockOffBits",
                   "nRasEntries", "globalHistoryLength"})
    cpuRun.vars[k] = queue.vars.at(k);
  // The rename, fetch and ROB generators need only the declarations.
  // BoomCore resolves child ports, so wait for sibling bodies here.
  if (linkChildren)
    linkChildren();
  cpuRun.coreBody(t, boundary, tile, execution.root);
  Factory mem(p, t.boom / "lsu/lsu.scala");
  in.lsuSource = &mem;
  Run memory(in, mem);
  for (auto &[id, param] : cpuRun.vars)
    if (id == "fLen" || id.starts_with("Causes_") ||
        id == "MINI_EXCEPTION_MEM_ORDERING")
      memory.vars[id] = param;
  memory.lsu(t, boundary, tile);
  if (in.serial != counts)
    reject("unsupported rename specialization set");
}
} // namespace native::upstream
