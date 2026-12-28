#include "regfile.h"

// Restricted Scala interpreter for Rocket's RVCDecoder. A def is expanded
// on each use, whereas a val binds the generated signal once per lexical block.
namespace native::upstream {
namespace {
using namespace elab;
using Seq = vector<string>;
struct Lexical {
  std::map<string, Code> methods;
  std::map<string, string> values;
};
struct Decoder {
  Module &m;
  int xlen, flen;
  bool mv;
  std::map<string, unsigned> counts;
  string prefix;
  unsigned depth = 0;
  Lexical global;
  vector<Code> defaults;
  string fresh(const string &key) { return numbered(key, counts[key]++); }
  string temp(const string &rhs) {
    auto v = fresh("_" + prefix + "_T");
    m.def(v, rhs);
    return v;
  }
  string name(const string &dst, string x) {
    if (dst.empty())
      return x;
    string base = "_" + prefix + "_T";
    auto &n = counts[base];
    if (n && numbered(base, n - 1) == x &&
        m.cls.body.back().starts_with("val " + x + " = ")) {
      --n;
      auto key = fresh(dst);
      m.cls.body.back().replace(4, x.size(), key);
      return key;
    }
    return x;
  }
  static unsigned number(const string &s) {
    size_t end;
    auto v = std::stoul(s, &end, 0);
    require(end == s.size() && v <= UINT32_MAX, "invalid RVC constant");
    return v;
  }
  static string uint(unsigned v, unsigned w = 0) {
    auto need = std::max(1, int(std::bit_width(v)));
    if (!w)
      w = need;
    require(w >= unsigned(need) && w <= 32, "invalid RVC literal width");
    return to_string(v) + ".U(" + to_string(w) + ".W)";
  }
  bool condition(Code code) const {
    Reader r{code};
    bool result = false;
    do {
      auto key = r.next().text;
      if (key == "useAddiForMv")
        result |= mv;
      else {
        require(key == "xLen" || key == "fLen", "unknown RVC feature " + key);
        int width = key == "xLen" ? xlen : flen;
        bool equal = r.take("==");
        if (!equal)
          r.need(">=");
        int bound = number(r.next().text);
        result |= equal ? width == bound : width >= bound;
      }
    } while (r.take("||"));
    r.done();
    return result;
  }
  string cat(const Seq &args, size_t start, size_t n, string label,
             bool root = false) {
    require(n > 0, "empty concatenation");
    if (n == 1)
      return args[start];
    size_t cut = n - n / 2;
    auto lo = cat(args, start + cut, n - cut, label + "_lo");
    auto hi = cat(args, start, cut, label + "_hi");
    auto op = "cat(" + hi + ", " + lo + ")";
    if (root)
      return temp(op);
    auto dest = fresh(label);
    m.def(dest, op);
    return dest;
  }
  string lookup(const Seq &xs, const string &key) {
    require(!xs.empty(), "empty decoder table");
    auto x = xs.front();
    for (unsigned i = 1; i < xs.size(); ++i) {
      auto match = temp("eq(" + key + ", " + uint(i) + ")");
      x = temp("mux(" + match + ", " + xs[i] + ", " + x + ")");
    }
    return x;
  }
  string scalar(Code code, const Lexical &env, const string &dst = {}) {
    Reader r{code};
    auto x = expr(r, env, dst);
    r.done();
    return name(dst, x);
  }
  void definitions(Reader &r, Lexical &env) {
    while (r.is("val") || r.is("def")) {
      Reader def{statement(r.code)};
      bool method = def.take("def");
      if (!method)
        def.need("val");
      auto key = def.next().text;
      if (method && def.is("(")) {
        require(key == "inst", "unsupported parameterized RVC helper");
        auto params = split(def.need("("));
        require(params.size() == 5, "unexpected inst signature");
        for (auto p : params) {
          auto i = find(p, "=");
          defaults.push_back(i == p.size() ? Code{} : p.subspan(i + 1));
        }
      }
      def.need("=");
      if (method)
        env.methods[key] = def.code;
      else {
        auto save = prefix;
        prefix += "_" + key;
        auto value = scalar(def.code, env, prefix);
        env.values[key] = value;
        prefix = save;
      }
    }
  }
  string operand(Reader &r, const Lexical &env, const string &dst) {
    if (r.take("!"))
      return temp("eq(" + operand(r, env, {}) + ", " + uint(0) + ")");
    if (r.is("{")) {
      Reader body{r.need("{")};
      auto inner = env;
      definitions(body, inner);
      return scalar(body.code, inner, dst);
    }
    if (r.take("if")) {
      bool yes = condition(r.need("("));
      auto n = find(r.code, "else");
      require(n < r.code.size(), "missing else");
      Code arm = yes ? r.code.first(n) : r.code.subspan(n + 1);
      r.code = {};
      return scalar(arm, env, dst);
    }
    if (r.is("(")) {
      auto sub = r.need("(");
      if (sub.size() == 3 && sub[1].text == "<<") {
        auto n = number(sub[2].text);
        require(n < 32, "invalid constant shift");
        r.need(".");
        r.need("U");
        return uint(number(sub[0].text) << n);
      }
      return scalar(sub, env);
    }
    auto id = r.next().text;
    if (id == "true" || id == "false") {
      r.need(".");
      r.need("B");
      return uint(id == "true");
    }
    if (std::isdigit(static_cast<unsigned char>(id[0]))) {
      r.need(".");
      r.need("U");
      unsigned width = 0;
      if (r.is("(")) {
        Reader size{r.need("(")};
        width = number(size.next().text);
        size.need(".");
        size.need("W");
        size.done();
        require(width > 0, "zero RVC width");
      }
      return uint(number(id), width);
    }
    if (id == "Fill") {
      auto args = split(r.need("("));
      auto n = number(args.at(0).front().text);
      require(n > 0 && n < 32 && args.size() == 2, "unsupported RVC fill");
      auto pred = scalar(args[1], env);
      return temp("mux(" + pred + ", " + uint((1u << n) - 1) + ", " +
                  uint(0, n) + ")");
    }
    if (id == "Cat" || id == "inst" || id == "Seq" || id == "Mux") {
      Seq xs;
      for (auto sub : split(r.need("(")))
        xs.push_back(scalar(sub, env));
      if (id == "Cat")
        return cat(xs, 0, xs.size(), prefix, true);
      if (id == "Seq")
        return lookup(xs, scalar(r.need("("), env));
      if (id == "Mux") {
        require(xs.size() == 3, "bad Mux arity");
        return temp("mux(" + xs[0] + ", " + xs[1] + ", " + xs[2] + ")");
      }
      require(!xs.empty() && xs.size() <= defaults.size(),
              "bad expanded instruction");
      while (xs.size() < defaults.size())
        xs.push_back(scalar(defaults[xs.size()], global));
      auto key = fresh(dst.empty() ? prefix + "_res" : dst);
      Reader inst{env.methods.at("inst")};
      Reader body{inst.need("{")};
      body.need("val");
      body.need("res");
      body.need("=");
      body.need("Wire");
      Reader wire{body.need("(")};
      wire.need("new");
      wire.need("ExpandedInstruction");
      wire.done();
      m.def(key, "Wire(ExpandedInstruction)");
      std::map<string, string> inputs = {{"bits", xs[0]},
                                         {"rd", xs[1]},
                                         {"rs1", xs[2]},
                                         {"rs2", xs[3]},
                                         {"rs3", xs[4]}};
      for (unsigned i = 0; i < xs.size(); ++i) {
        body.need("res");
        body.need(".");
        auto field = body.next().text;
        body.need(":=");
        m.assign(key + "." + field, inputs.at(body.next().text));
      }
      body.need("res");
      body.done();
      return key;
    }
    if (env.values.contains(id))
      return env.values.at(id);
    require(env.methods.contains(id) && ++depth <= 16,
            "invalid RVC helper " + id);
    auto value =
        scalar(env.methods.at(id), env, r.code.empty() ? dst : string{});
    --depth;
    return value;
  }
  string expr(Reader &r, const Lexical &env, const string &dst, int min = 1) {
    static const std::map<string, std::pair<int, string>> ops = {
        {"||", {1, "or"}},
        {"|", {1, "or"}},
        {"&&", {2, "and"}},
        {"===", {3, "eq"}},
        {"=/=", {3, "neq"}}};
    string x = operand(r, env, dst);
    while (!r.code.empty()) {
      if (r.is("(")) {
        Reader bits{r.need("(")};
        auto high = number(bits.next().text);
        auto low = bits.take(",") ? number(bits.next().text) : high;
        bits.done();
        require(high >= low && high < 32, "invalid RVC slice");
        x = temp("bits(" + x + ", " + to_string(high) + ", " + to_string(low) +
                 ")");
      } else if (r.take(".")) {
        if (r.take("orR"))
          x = temp("orr(" + x + ")");
        else {
          r.need("andR");
          x = temp("andr(" + x + ")");
        }
      } else if (r.take(">>")) {
        unsigned shift = number(r.next().text);
        x = temp("shr(" + x + ", " + to_string(shift) + ")");
      } else {
        auto key = r.code.front().text;
        require(ops.contains(key), "unknown RVC operator " + key);
        auto [prec, op] = ops.at(key);
        if (prec < min)
          break;
        r.next();
        auto rhs = expr(r, env, {}, prec + 1);
        x = temp(op + "(" + x + ", " + rhs + ")");
      }
    }
    return x;
  }
  string decode(const string &id) {
    Reader fn{global.methods.at(id)};
    Reader body{fn.need("{")};
    Reader seq{statement(body.code)};
    seq.need("val");
    auto table = seq.next().text;
    seq.need("=");
    prefix += "_" + table;
    Seq entries;
    do {
      auto sub = global.methods.at(seq.next().text);
      auto local = global;
      Reader q{sub};
      if (q.is("{")) {
        q.code = q.need("{");
        definitions(q, local);
      }
      q.need("Seq");
      unsigned repeat = 1;
      if (q.take(".")) {
        q.need("fill");
        repeat = number(q.need("(").front().text);
        require(repeat <= 32, "invalid quadrant size");
      }
      auto values = split(q.need("("));
      q.done();
      require(repeat * values.size() == 8, "expected 8 entries per quadrant");
      for (unsigned i = 0; i < repeat; i++)
        for (auto item : values)
          entries.push_back(
              scalar(item, local, prefix + "_" + to_string(entries.size())));
    } while (seq.take("++"));
    seq.done();
    require(entries.size() == 32, "incomplete RVC decode");
    body.need(table);
    prefix.resize(prefix.size() - table.size() - 1);
    auto key = scalar(body.need("("), global);
    body.done();
    return lookup(entries, key);
  }
};
} // namespace
void buildCompressed(Program &p, const Tree &tree, const Value &core) {
  buildCompressed(p, tree, core,
                  core.type == "RocketCoreParams"
                      ? tree.rocket / "rocket/IBuf.scala"
                      : tree.boom / "common/consts.scala");
}
void buildCompressed(Program &p, const Tree &tree, const Value &core,
                     const fs::path &path) {
  require(core.at("useCompressed").asBool(),
          "compressed instructions disabled");
  Scala caller(readSource(path));
  caller.seek("new RVCExpander)");
  auto file = tree.rocket / "rocket/RVC.scala";
  Source source(file);
  Scala s(readSource(file));
  s.seek("class RVCExpander(useAddiForMv:Boolean=");
  bool mv = s.take("true");
  if (!mv)
    s.expect("false");
  s.seek("val io = IO(new Bundle { val in = Input(UInt(32.W)) val out = "
         "Output(new ExpandedInstruction) "
         "val rvc = Output(Bool()) val ill = Output(Bool()) }) "
         "if(usingCompressed){");
  record(p, "NativeCompressedIO",
         {"flip in: U32", "out: ExpandedInstruction", "rvc: U1", "ill: U1"});
  Module m(p, "RVCExpander", "RVCExpander", "io", "NativeCompressedIO");
  Decoder gen{m,
              core.at("xLen").asInt(),
              core.at("fpu").at("fLen").asInt(),
              mv,
              {},
              "io_rvc",
              0,
              {},
              {}};
  Reader methods{classBody(source.root, "RVCDecoder")};
  gen.global.values["x"] = "io.in";
  gen.definitions(methods, gen.global);
  methods.done();
  s.expect("io.rvc := io.in(1,0) =/= 3.U val decoder = new "
           "RVCDecoder(io.in,xLen,fLen,useAddiForMv)");
  auto tag = gen.temp("bits(io.in, 1, 0)");
  m.assign("io.rvc", gen.temp("neq(" + tag + ", 3.U(2.W))"));
  while (!s.take("}")) {
    auto dst = s.ref();
    s.expect(":= decoder.");
    gen.prefix = dst;
    std::replace(gen.prefix.begin(), gen.prefix.end(), '.', '_');
    m.assign(dst, gen.decode(s.id()));
  }
}
} // namespace native::upstream
