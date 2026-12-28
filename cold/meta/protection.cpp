#include "protection.h"
#include <bit>

namespace native::upstream {
namespace {
using Env = std::map<string, string>;
string literal(unsigned n) {
  return to_string(n) + ".U(" + to_string(std::max(1, int(std::bit_width(n)))) +
         ".W)";
}
struct Checker {
  Module &m;
  int lg, align, granularity;
  Scala defs;
  std::map<string, unsigned> counts;
  string prefix;
  unsigned depth = 0;
  string emit(const string &op) {
    auto base = "_" + prefix + "_T";
    auto key = numbered(base, counts[base]++);
    m.def(key, op);
    return key;
  }
  string bind(const string &label, const string &value) {
    if (value == literal(1))
      return value;
    auto base = "_" + prefix + "_T";
    auto &counter = counts[base];
    require(counter && numbered(base, counter - 1) == value &&
                m.cls.body.back().starts_with("val " + value + " = "),
            "expected a combinational result for " + label);
    counter--;
    auto name = numbered(label, counts[label]++);
    m.cls.body.back().replace(4, value.size(), name);
    return name;
  }
  string binary(const string &op, const string &x, const string &y) {
    return emit(op + "(" + x + ", " + y + ")");
  }
  string ref(const Env &env, string path) {
    auto dot = path.find('.');
    auto id = path.substr(0, dot);
    return env.contains(id) ? env.at(id) + path.substr(id.size()) : path;
  }
  string vals(Scala &s, Env env) {
    auto scope = prefix;
    while (s.take("val")) {
      auto name = s.id();
      s.expect("=");
      prefix = scope + "_" + name;
      auto rhs = expression(s, env);
      env[name] = bind(prefix, rhs);
      prefix = scope;
    }
    auto out = expression(s, env);
    s.expect("}");
    return out;
  }
  // The selected PMP methods have pure bodies. Bind arguments before
  // entering the helper so each expression is evaluated once in Scala order.
  string method(string id, const string &self, const vector<string> &args) {
    require(++depth <= 12, "recursive PMP helper");
    auto s = defs;
    s.seek("def " + id);
    Env local{{"self", self}};
    if (s.take("(")) {
      size_t i = 0;
      do {
        auto key = s.id();
        s.expect(":");
        auto type = s.id();
        require(type == "UInt" || type == "PMP" || type == "Int",
                "unsupported PMP argument");
        local[key] = args.at(i++);
      } while (s.take(","));
      require(i == args.size(), "PMP method arity");
      s.expect(")");
    } else
      require(args.empty(), "PMP accessor arity");
    s.take(":Bool");
    s.expect("=");
    bool block = s.take("{");
    if (id == "pow2Match") {
      s.expect("def eval(a:UInt,b:UInt,m:UInt)=");
      s.seek("if");
    } else if (id == "boundMatch" || id == "aligned")
      s.expect("if");
    if (id == "pow2Match" || id == "boundMatch" || id == "aligned") {
      s.expect("(lgMaxSize <= pmpGranularity.log2)");
      if (lg <= int(std::bit_width(unsigned(granularity - 1)))) {
        --depth;
        if (id == "aligned") {
          s.expect("true.B");
          return literal(1);
        }
        s.expect("{");
        return vals(s, local);
      }
      if (id == "aligned")
        s.expect("true.B");
      else
        s.skipBlock();
      s.expect("else {");
      auto result = vals(s, local);
      if (block)
        s.expect("}");
      --depth;
      return result;
    }
    require(!block, "unsupported PMP method block");
    auto result = expression(s, local);
    --depth;
    return result;
  }
  int constant(Scala &s) {
    if (s.take("lgMaxSize"))
      return lg;
    if (s.take("lgAlign"))
      return align;
    return program_detail::integer(s.next());
  }
  string term(Scala &s, const Env &env) {
    if (s.take("!"))
      return binary("eq", term(s, env), literal(0));
    if (s.take("~"))
      return emit("not(" + term(s, env) + ")");
    if (s.take("(pmpGranularity-1).U"))
      return literal(granularity - 1);
    if (s.take("(")) {
      auto v = expression(s, env);
      s.expect(")");
      return v;
    }
    if (s.take("PRV.S.U"))
      return literal(1);
    if (s.take("idx.U"))
      return env.at("idx");
    if (s.take("0x1.U"))
      return literal(1);
    if (s.take("0.U"))
      return literal(0);
    string path = s.ref();
    auto self = env.at("self");
    string v;
    if (path == "lgMaxSize")
      return to_string(lg);
    if (path == "mask" || path == "addr" || path.starts_with("cfg."))
      v = self + "." + path;
    else if (path == "napot" || path == "torNotNAPOT" || path == "comparand")
      v = method(path, self, {});
    else if (path == "prev.comparand")
      v = method("comparand", env.at("prev"), {});
    else if (path == "Mux" || path == "Cat" || path == "UIntToOH1" ||
             path == "eval" || path == "pow2Match" || path == "rangeMatch" ||
             path == "boundMatch" || path == "upperBoundMatch" ||
             path == "prev.lowerBoundMatch" || path == "pmp.hit" ||
             path == "pmp.aligned") {
      vector<string> args;
      s.expect("(");
      do {
        args.push_back(expression(s, env));
      } while (s.take(","));
      s.expect(")");
      if (path == "Mux")
        return emit("mux(" + args.at(0) + ", " + args.at(1) + ", " +
                    args.at(2) + ")");
      if (path == "Cat") {
        auto hi = numbered(prefix + "_hi", counts[prefix + "_hi"]++);
        m.def(hi, "cat(" + args.at(0) + ", " + args.at(1) + ")");
        return binary("cat", hi, args.at(2));
      }
      if (path == "UIntToOH1") {
        require(args.at(1) == to_string(lg), "unexpected mask size");
        auto mask = binary("dshl", literal((1u << lg) - 1), args.at(0));
        auto slice = emit("bits(" + mask + ", " + to_string(lg - 1) + ", 0)");
        return emit("not(" + slice + ")");
      }
      if (auto dot = path.find('.'); dot != string::npos) {
        self = env.at(path.substr(0, dot));
        path = path.substr(dot + 1);
      }
      return method(path, self, args);
    } else
      v = ref(env, path);
    if (s.take("(")) {
      int hi = constant(s);
      if (s.take("-1"))
        hi--;
      auto lo = s.take(",") ? constant(s) : hi;
      s.expect(")");
      require(hi >= lo && lo >= 0, "bad PMP bits");
      v = emit("bits(" + v + ", " + to_string(hi) + ", " + to_string(lo) + ")");
    }
    return v;
  }
  string expression(Scala &s, const Env &env, int min = 1) {
    static const std::map<string_view, std::pair<int, string>> ops = {
        {"||", {1, "or"}},   {"|", {1, "or"}},  {"^", {2, "xor"}},
        {"&&", {3, "and"}},  {"&", {3, "and"}}, {"===", {4, "eq"}},
        {"=/=", {4, "neq"}}, {"<", {5, "lt"}},  {">", {5, "gt"}},
        {">>", {5, "shr"}},  {"<<", {5, "shl"}}};
    string x = term(s, env);
    while (ops.contains(s.peek())) {
      auto [prec, op] = ops.at(s.peek());
      if (prec < min)
        break;
      s.next();
      string y = op == "shr" || op == "shl" ? to_string(constant(s))
                                            : expression(s, env, prec + 1);
      x = binary(op, x, y);
    }
    return x;
  }
  void covers(Scala &s, Env &env) {
    s.expect("((name,idx)<-Seq(");
    vector<string> labels;
    do {
      if (s.take("if(pmpGranularity <= 4)")) {
        string yes = s.next();
        s.expect("else");
        string no = s.next();
        labels.push_back(granularity <= 4 ? yes : no);
      } else
        labels.push_back(s.next());
    } while (s.take(","));
    s.expect(").zipWithIndex; if name.nonEmpty)");
    bool nested = s.take("{");
    auto body = s;
    for (unsigned i = 0; i < labels.size(); ++i) {
      if (labels[i] == "\"\"")
        continue;
      s = body;
      env["idx"] = literal(i);
      do {
        s.expect("property.cover(");
        expression(s, env);
        s.expect(",");
        s.take("s");
        s.next();
        s.expect(",");
        s.next();
        s.expect(")");
      } while (nested && !s.take("}"));
    }
  }
  string entry(Scala s, string previous, string pmp, string lower, bool last) {
    Env env = {
        {"self", pmp}, {"pmp", pmp}, {"prevPMP", lower}, {"prev", previous}};
    prefix = "res";
    while (!s.take("}")) {
      if (s.take("for"))
        covers(s, env);
      else if (s.take("val")) {
        auto name = s.id();
        s.expect("=");
        prefix = "res_" + name;
        if (s.take("WireInit(pmp)")) {
          auto wire = numbered(prefix, counts[prefix]++);
          m.def(wire, "Wire(PMP)");
          m.assign(wire, pmp);
          env[name] = wire;
        } else
          env[name] = bind(prefix, expression(s, env));
        prefix = "res";
      } else if (s.peek() == "cur") {
        auto dest = s.ref();
        s.expect(":=");
        prefix = "res_" + dest;
        std::replace(prefix.begin(), prefix.end(), '.', '_');
        m.assign(ref(env, dest), expression(s, env));
        prefix = "res";
      } else if (s.peek() == "Mux") {
        auto value = expression(s, env);
        s.expect("}");
        return last ? bind(prefix, value) : value;
      } else {
        s.expect("property.cover(");
        expression(s, env);
        s.expect(",");
        s.take("s");
        s.next();
        s.expect(",");
        s.next();
        s.expect(")");
      }
    }
    s.fail("missing PMP fold result");
  }
  void run(int n) {
    auto s = defs;
    s.seek("class PMPChecker(lgMaxSize:Int)");
    s.seek("val io = IO(new Bundle { val prv = Input(UInt(PRV.SZ.W)) val pmp = "
           "Input(Vec(nPMPs,new PMP)) "
           "val addr = Input(UInt(paddrBits.W)) val size = "
           "Input(UInt(log2Ceil(lgMaxSize+1).W)) "
           "val r = Output(Bool()) val w = Output(Bool()) val x = "
           "Output(Bool()) })");
    s.expect("val default = if(io.pmp.isEmpty) true.B else");
    Env env = {{"self", "pmp0"}};
    prefix = "default";
    bind(prefix, expression(s, env));
    s.expect("val pmp0 = WireInit(0.U.asTypeOf(new PMP))");
    m.def("_pmp0_WIRE", "Wire(PMP)");
    auto &fields = m.program.bundles.at("PMP").leaves;
    for (auto i = fields.begin(); i != fields.end(); ++i) {
      auto field = i->first;
      int w = field == ".addr"                           ? 30
              : field == ".mask"                         ? 32
              : field == ".cfg.a" || field == ".cfg.res" ? 2
                                                         : 1;
      m.assign("_pmp0_WIRE" + field, "0.U(" + to_string(w) + ".W)");
    }
    m.def("pmp0", "Wire(PMP)");
    m.assign("pmp0", "_pmp0_WIRE");
    while (s.peek() == "pmp0") {
      auto dst = s.ref();
      s.expect(":=");
      m.assign(dst, s.ref());
    }
    s.expect("val res = (io.pmp zip (pmp0 +: io.pmp)).reverse.foldLeft(pmp0) { "
             "case (prev,(pmp,prevPMP)) =>");
    string prev = "pmp0";
    for (int i = n; i-- > 0;)
      prev = entry(s, prev, index("io.pmp", i),
                   i ? index("io.pmp", i - 1) : "pmp0", i == 0);
    s.seek("Mux(hit,cur,prev) }");
    while (!s.take("}")) {
      auto dst = s.ref();
      s.expect(":=");
      m.assign(dst, s.ref());
    }
  }
};
vector<int> sizes(const Value &core) {
  return {int(std::bit_width(unsigned(core.at("xLen").asInt() / 8 - 1))),
          int(std::bit_width(unsigned(core.at("fetchWidth").asInt() * 2 - 1)))};
}
} // namespace
void protectionClasses(std::set<string> &keys, const Value &core) {
  for (int size : sizes(core))
    keys.insert("PMPChecker_s" + to_string(size));
}
void buildProtection(Program &p, const Tree &tree, const Boundary &b,
                     const Value &core) {
  Scala defs(readSource(tree.rocket / "rocket/PMP.scala"));
  auto properties = defs;
  properties.seek("object PMP { def lgAlign =");
  int align = program_detail::integer(properties.next());
  bool rocket = core.type == "RocketCoreParams";
  int gran;
  if (rocket) {
    Scala params(readSource(tree.rocket / "rocket/RocketCore.scala"));
    params.seek("val pmpGranularity:Int=if(useHypervisor)4096 else");
    require(!core.at("useHypervisor").asBool(), "hypervisor PMP unsupported");
    gran = program_detail::integer(params.next());
  } else {
    Scala params(readSource(tree.boom / "common/parameters.scala"));
    params.seek("val pmpGranularity:Int=");
    gran = program_detail::integer(params.next());
  }
  int n = core.at("nPMPs").asInt();
  require(n > 0 && n <= 64 && gran == 4 && align == 2 && b.addressBits == 32,
          "unsupported PMP configuration");
  Scala lsu(readSource(rocket ? tree.rocket / "rocket/DCache.scala"
                              : tree.boom / "lsu/lsu.scala"));
  lsu.seek(
      rocket
          ? "new TLB(false,log2Ceil(coreDataBytes),"
          : "new NBDTLB(instruction=false,lgMaxSize=log2Ceil(coreDataBytes),");
  Scala fetch(readSource(rocket ? tree.rocket / "rocket/Frontend.scala"
                                : tree.boom / "ifu/frontend.scala"));
  fetch.seek("new TLB(true,log2Ceil(fetchBytes),");
  for (int size : sizes(core)) {
    require(size >= 2 && size < 16, "unsupported PMP transfer size");
    auto name = "PMPChecker_s" + to_string(size);
    record(p, name + "_IO",
           {"flip prv: U2", "flip pmp: Vec(" + to_string(n) + ", PMP)",
            "flip addr: U32",
            "flip size: " + bits(std::bit_width(unsigned(size))), "r: U1",
            "w: U1", "x: U1"});
    Module m(p, name, name, "io", name + "_IO");
    Checker{m, size, align, gran, defs, {}, ""}.run(n);
  }
}
} // namespace native::upstream
