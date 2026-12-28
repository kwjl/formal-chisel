#include "execution.h"
#include <bit>

// Rocket's iterative MulDiv. Elaborate the DecodeLogic tables, Scala
// constants, expressions, state transitions and scanLeft recurrence together.
namespace native::upstream {
namespace {
using Symbols = std::map<string, string>;
const string zero = "0.U(1.W)", one = "1.U(1.W)";
string literal(uint64_t n, unsigned width = 0) {
  if (!width)
    width = std::max<unsigned>(1, std::bit_width(n));
  return to_string(n) + ".U(" + to_string(width) + ".W)";
}
bool decimal(string_view x) {
  return !x.empty() && x.size() <= 9 &&
         x.find_first_not_of("0123456789") == string_view::npos;
}
int num(const string &x) {
  require(decimal(x), "expected nonnegative Scala Int: " + x);
  return std::stoi(x);
}
string baseName(string s) {
  std::replace(s.begin(), s.end(), '.', '_');
  return s;
}

// For each output, cover the asserted minterms by the widest compatible
// implicants. A product can feed multiple outputs. A don't-care may be
// absorbed, but no product may cover an explicitly false result.
struct Product {
  unsigned value, mask, outputs = 0;
  string pattern() const {
    string s;
    for (int b = 2; b >= 0; --b)
      s += !(mask & (1u << b)) ? '?' : (value & (1u << b)) ? '1' : '0';
    return s;
  }
};
vector<Product> minimize(const vector<string> &rows) {
  std::map<std::pair<unsigned, unsigned>, unsigned> products;
  for (unsigned k = 0; k < 4; ++k) {
    unsigned yes = 0, no = 0;
    for (unsigned i = 0; i < 8; ++i) {
      auto c = rows.at(i).at(3 - k);
      if (c == 'Y')
        yes |= 1u << i;
      if (c == 'N')
        no |= 1u << i;
    }
    if (!yes)
      continue;
    require(no, "constant multiplier control unsupported");
    unsigned pending = yes;
    while (pending) {
      int score = 0;
      unsigned coverage = 0;
      Product best{};
      for (unsigned mask = 1; mask < 8; ++mask)
        for (unsigned value = 0; value < 8; ++value) {
          if (value & ~mask)
            continue;
          unsigned hits = 0;
          for (unsigned i = 0; i < 8; ++i)
            if ((i & mask) == value)
              hits |= 1u << i;
          if ((hits & no) || !(hits & pending))
            continue;
          auto rank = 8 * std::popcount(hits & pending) + std::popcount(hits);
          if (rank > score) {
            best = {value, mask};
            score = rank;
            coverage = hits;
          }
        }
      require(score > 0, "incomplete multiply/divide PLA");
      products[{best.value, best.mask}] |= 1u << k;
      pending &= ~coverage;
    }
  }
  vector<Product> out;
  for (auto &[term, mask] : products)
    out.push_back({term.first, term.second, mask});
  return out;
}

struct Divider : Module {
  Symbols env;
  std::map<string, unsigned> serial;
  string target;
  int w, mulw, mu, du;
  bool early, fast;
  vector<string> unrolls;
  explicit Divider(Program &p, const Value &core)
      : Module(p, "MulDiv", "MulDiv", "io", "MultiplierIO") {
    auto &cfg = core.at("mulDiv");
    w = core.at("xLen").asInt();
    mu = cfg.at("mulUnroll").asInt();
    du = cfg.at("divUnroll").asInt();
    int granularity = cfg.at("divEarlyOutGranularity").asInt();
    require(w == 64 && mu >= 0 && mu <= w / 2 && du > 0 && du <= w &&
                granularity > 0 && granularity <= w,
            "unsupported MulDiv width or unroll");
    mulw = mu ? (w + mu - 1) / mu * mu : w;
    fast = mu && w / 2 > mu && w % (2 * mu) == 0;
    early = cfg.at("divEarlyOut").asBool();
    env = {{"w", to_string(w)},
           {"mulw", to_string(mulw)},
           {"cfg.mulUnroll", to_string(mu)},
           {"cfg.divUnroll", to_string(du)},
           {"cfg.mulEarlyOut", cfg.at("mulEarlyOut").asBool() ? "1" : "0"},
           {"cfg.divEarlyOutGranularity", to_string(granularity)},
           {"fastMulW", fast ? "1" : "0"},
           {"true", "1"},
           {"false", "0"}};
  }
  string fresh(const string &id) { return numbered(id, serial[id]++); }
  string stem() const { return target.empty() ? "_T" : "_" + target + "_T"; }
  string op(const string &fn, const string &a, const string &b = "",
            const string &c = "") {
    auto value = fresh(stem());
    def(value, fn + "(" + a + (b.empty() ? "" : ", " + b) +
                   (c.empty() ? "" : ", " + c) + ")");
    return value;
  }
  string name(const string &id, const string &value) {
    auto &next = serial[stem()];
    if (next && value == numbered(stem(), next - 1) &&
        cls.body.back().starts_with("val " + value + " = ")) {
      --next;
      auto dst = fresh(id);
      cls.body.back().replace(4, value.size(), dst);
      return dst;
    }
    return value;
  }
  string bit(const string &v, int hi, int lo = -1) {
    return op("bits", v, to_string(hi), to_string(lo < 0 ? hi : lo));
  }
  string fixed(const string &fn, const string &a, const string &b) {
    return op("tail", op(fn, a, b), "1");
  }
  string lookup(const string &id) {
    if (env.contains(id))
      return env.at(id);
    if (id.starts_with("io.") || id.starts_with("req."))
      return id;
    throw std::runtime_error("unknown MulDiv binding " + id);
  }
  void decode(Scala &s, const Tree &tree) {
    Scala alu(readSource(tree.rocket / "rocket/ALU.scala"));
    alu.seek("def FN_X = BitPat(\"b?????\")");
    std::map<string, unsigned> codes;
    for (int i = 0; i < 8; ++i) {
      alu.expect("def");
      auto id = alu.id();
      alu.expect("=");
      codes[id] = num(alu.next());
      alu.expect(".U");
    }
    alu.seek("def FN_DIV =");
    codes["FN_DIV"] = codes.at(alu.id());
    for (int i = 1; i < 8; ++i) {
      alu.expect("def");
      auto id = alu.id();
      alu.expect("=");
      codes[id] = codes.at(alu.id());
    }
    vector<string> table(8);
    for (string key : {"mulDecode", "divDecode"}) {
      s.expect("val " + key + " = List(");
      do {
        auto code = codes.at(s.id());
        require(code < 8 && table[code].empty(),
                "duplicate MulDiv decode entry");
        s.expect("-> List(");
        do {
          auto v = s.id();
          require(v == "Y" || v == "X" || v == "N",
                  "unsupported MulDiv decode value");
          table[code] += v;
        } while (s.take(","));
        s.expect(")");
        if (key == "mulDecode" && !mu)
          table[code] = "NNNN";
      } while (s.take(","));
      s.expect(")");
    }
    for (auto &row : table)
      require(row.size() == 4, "incomplete MulDiv decoder");
    s.expect("val cmdMul :: cmdHi :: lhsSigned :: rhsSigned :: Nil = "
             "DecodeLogic(io.req.bits.fn,List(X,X,X,X),"
             "(if(cfg.divUnroll!=0) divDecode else Nil) ++ "
             "(if(cfg.mulUnroll!=0) mulDecode else Nil)).map(_.asBool)");
    auto terms = minimize(table);
    def("decoded_plaInput", "Wire(U3)");
    def("decoded_invInputs", "not(decoded_plaInput)");
    def("decoded", "Wire(U4)");
    vector<vector<string>> groups(4);
    // Chisel allocates temporary names in minimizer iteration order, then
    // emits them in sorted BitPat order. Preserve those suffixes solely
    // for name compatibility with the pinned six-product decoder.
    static constexpr unsigned suffix[] = {3, 4, 2, 0, 1, 5};
    for (unsigned i = 0; i < terms.size(); ++i) {
      auto index = terms.size() == std::size(suffix) ? suffix[i] : i;
      auto id = "decoded_andMatrixOutputs_" + to_string(index) + "_2";
      def(id, "product(decoded_plaInput, decoded_invInputs, \"" +
                  terms[i].pattern() + "\")");
      for (unsigned j = 0; j < 4; ++j)
        if (terms[i].outputs & (1u << j))
          groups[j].push_back(id);
    }
    auto pack = [&](const string &id, vector<string> xs) {
      auto lo = name(id + "_lo", op("cat", xs[1], xs[0]));
      auto hi = name(id + "_hi", op("cat", xs[3], xs[2]));
      name(id, op("cat", hi, lo));
    };
    vector<string> bits;
    target = "decoded_orMatrixOutputs";
    for (auto &group : groups) {
      if (group.empty()) {
        bits.push_back(zero);
        continue;
      }
      auto v = group.front();
      for (unsigned i = 1; i < group.size(); ++i)
        v = op("cat", v, group[i]);
      bits.push_back(op("orr", v));
    }
    pack(target, bits);
    target = "decoded_invMatrixOutputs";
    for (int i = 0; i < 4; ++i)
      bits[i] = bit("decoded_orMatrixOutputs", i);
    pack(target, bits);
    assign("decoded", target);
    assign("decoded_plaInput", "io.req.bits.fn");
    target.clear();
    for (int i = 0; i < 4; ++i)
      bits[i] = bit("decoded", 3 - i);
    int i = 0;
    for (string id : {"cmdMul", "cmdHi", "lhsSigned", "rhsSigned"})
      env[id] = name(id, bit(bits[i++], 0));
  }

  // The Chisel Log2 primitive recurses on power-of-two halves. Its base
  // case is a four-bit priority encoder.
  string log2(const string &x, int n) {
    if (n == 4) {
      auto b3 = bit(x, 3);
      auto b2 = bit(x, 2);
      auto b1 = bit(x, 1);
      auto low = op("mux", b2, literal(2), b1);
      return op("mux", b3, literal(3), low);
    }
    require(n > 4 && std::has_single_bit(unsigned(n)),
            "unsupported Log2 width");
    auto hi = name(target + "_hi", bit(x, n - 1, n / 2));
    auto lo = name(target + "_lo", bit(x, n / 2 - 1, 0));
    auto select = name(target + "_useHi", op("orr", hi));
    auto a = log2(hi, n / 2);
    auto b = log2(lo, n / 2);
    return op("cat", select, op("mux", select, a, b));
  }
  string half(const string &v) {
    auto dw = op("eq", v + ".dw", env.at("DW_32"));
    return op("and", w > 32 ? one : zero, dw);
  }
  string primary(Scala &s) {
    auto t = string(s.peek());
    if (decimal(t))
      return s.next();
    if (s.take("!"))
      return op("eq", atom(s), zero);
    if (s.take("~"))
      return op("not", atom(s));
    if (s.take("-"))
      return fixed("sub", zero, atom(s));
    if (s.take("(BigInt(-1) << mulw).S")) {
      // Decimal BigInt for the signed early-out mask, including bit 64.
      string value = "1";
      for (int j = 0; j < mulw; ++j) {
        int carry = 0;
        for (auto it = value.rbegin(); it != value.rend(); ++it) {
          int x = (*it - '0') * 2 + carry;
          *it = '0' + x % 10;
          carry = x / 10;
        }
        if (carry)
          value.insert(value.begin(), '1');
      }
      return "(-" + value + ").S(" + to_string(mulw + 1) + ".W)";
    }
    if (s.take("(")) {
      auto v = expr(s);
      s.expect(")");
      return v;
    }
    if (s.take("if(fastMulW)")) {
      if (fast) {
        auto v = expr(s);
        s.expect("else 0.U");
        return v;
      }
      s.expect("Mux[UInt](cmdMul && "
               "halfWidth(io.req.bits),(w/cfg.mulUnroll/2).U,0.U) else");
      return expr(s);
    }
    if (s.take("Mux")) {
      s.take("[UInt]");
      s.expect("(");
      auto pred = expr(s);
      s.expect(",");
      auto a = expr(s);
      s.expect(",");
      auto b = expr(s);
      s.expect(")");
      return op("mux", pred, a, b);
    }
    if (s.take("Cat(")) {
      auto a = expr(s);
      s.expect(",");
      auto b = expr(s);
      string c;
      if (s.take(","))
        c = expr(s);
      s.expect(")");
      if (a == "prod")
        a = name(target + "_hi", op("asUInt", a));
      if (c.empty())
        return op("cat", a, b);
      auto hi = name(target + "_hi", op("cat", a, b));
      return op("cat", hi, c);
    }
    if (s.take("Fill(")) {
      auto n = num(expr(s));
      s.expect(",");
      auto v = expr(s);
      s.expect(")");
      require(n > 0 && n < 64, "unsupported Fill width");
      return op("mux", v, literal((1ull << n) - 1, n), literal(0, n));
    }
    if (s.take("Log2(")) {
      auto x = expr(s);
      s.expect(",");
      int n = num(expr(s));
      s.expect(")");
      return log2(x, n);
    }
    if (s.take("log2Floor(") || s.take("log2Ceil(") || s.take("log2Up(")) {
      unsigned n = num(expr(s));
      s.expect(")");
      require(n, "log2(0)");
      return to_string(t == "log2Floor" ? std::bit_width(n) - 1
                                        : std::bit_width(n - 1));
    }
    if (s.take("halfWidth(")) {
      auto req = s.ref();
      s.expect(")");
      return half(req);
    }
    if (s.take("unrolls")) {
      require(!unrolls.empty(), "no divider iterations");
      if (s.take(".last"))
        return unrolls.back();
      s.expect("(");
      unsigned idx = num(expr(s));
      s.expect(")");
      return unrolls.at(idx);
    }
    auto id = s.id();
    if (id == "io" || id == "req" || id == "cfg") {
      while (s.take(".")) {
        auto field = s.id();
        if (field == "U") {
          return literal(num(lookup(id)));
        }
        if (field == "fire")
          return op("and", id + ".ready", id + ".valid");
        id += "." + field;
      }
    }
    return lookup(id);
  }
  string atom(Scala &s) {
    auto v = primary(s);
    while (true) {
      if (s.take(".asSInt"))
        v = op("asSInt", v);
      else if (s.take(".B"))
        v = num(v) ? one : zero;
      else if (s.take(".U")) {
        unsigned w = 0;
        if (s.take("(")) {
          w = num(expr(s));
          s.expect(".W)");
        }
        v = literal(num(v), w);
      } else if (s.take("(")) {
        int hi = num(expr(s));
        int lo = s.take(",") ? num(expr(s)) : hi;
        s.expect(")");
        require(hi >= lo, "invalid indexed bits");
        v = bit(v, hi, lo);
      } else
        break;
    }
    return v;
  }
  string expr(Scala &s, unsigned min = 0) {
    static const std::map<string_view, std::pair<unsigned, string>> ops{
        {"||", {0, "or"}},   {"|", {0, "or"}},   {"^", {1, "xor"}},
        {"&&", {2, "and"}},  {"&", {2, "and"}},  {"===", {3, "eq"}},
        {"=/=", {3, "neq"}}, {">=", {4, "geq"}}, {"<<", {4, "dshl"}},
        {">>", {4, "dshr"}}, {"+", {5, "add"}},  {"-", {5, "sub"}},
        {"*", {6, "mul"}},   {"/", {6, "div"}},  {"%", {6, "mod"}},
        {"max", {0, "max"}}};
    auto a = atom(s);
    for (;;) {
      auto it = ops.find(s.peek());
      if (it == ops.end() || it->second.first < min)
        return a;
      auto [prec, fn] = it->second;
      s.next();
      auto b = expr(s, prec + 1);
      if (decimal(a) && decimal(b)) {
        int64_t x = num(a), y = num(b);
        if (fn == "add")
          x += y;
        else if (fn == "sub")
          x -= y;
        else if (fn == "mul")
          x *= y;
        else if (fn == "div" && y)
          x /= y;
        else if (fn == "mod" && y)
          x %= y;
        else if (fn == "max")
          x = std::max(x, y);
        else if (fn == "dshl" && y < 30)
          x <<= y;
        else
          s.fail("unsupported static expression");
        require(x >= 0 && x < 1000000000, "MulDiv integer out of range");
        a = to_string(x);
      } else if (fn == "add" || fn == "sub") {
        a = fixed(fn, a, b);
        if (target == "prod")
          a = op("asSInt", a);
      } else if ((fn == "dshl" || fn == "dshr") && decimal(b)) {
        a = op(fn.substr(1), a, b);
      } else
        a = op(fn, a, b);
    }
  }
  // Execute the source sext helper twice, binding its tuple results to
  // the caller's names. The val scopes inside the helper are shared.
  void operands(Scala &s) {
    s.expect("require(w == 32 || w == 64) def halfWidth(req:MultiplierReq) = "
             "(w > 32).B && req.dw === DW_32"
             " def sext(x:Bits,halfW:Bool,signed:Bool) = {");
    auto source = s.before("}");
    s.expect("}");
    for (int side = 0; side < 2; ++side) {
      s.expect("val (");
      auto data = s.id();
      s.expect(",");
      auto sign = s.id();
      s.expect(") = sext(");
      target.clear();
      env["x"] = expr(s);
      s.expect(",");
      env["halfW"] = expr(s);
      s.expect(",");
      env["signed"] = expr(s);
      s.expect(")");
      Scala body(source);
      body.expect("val sign =");
      target = "sign";
      auto condition = expr(body);
      env[sign] = env["sign"] = name(sign, condition);
      body.expect("val hi =");
      target = "hi";
      Scala high(body.before("(Cat("));
      auto hi = expr(high);
      env["hi"] = name("hi", hi);
      require(high.peek().empty(),
              "unexpected high-half expression suffix in MulDiv");
      body.expect("(");
      target.clear();
      auto bits = expr(body);
      env[data] = name(data, bits);
      body.expect(",sign)");
      require(body.peek().empty(), "unexpected MulDiv sext suffix");
    }
  }
  void scan(Scala &s) {
    s.expect("((0 until cfg.divUnroll) scanLeft remainder) { case (rem,i) =>"
             "val difference = if(i == 0) subtractor else rem(2*w,w) - "
             "divisor(w-1,0)");
    auto source = s.before("}");
    s.expect("}.tail");
    string rem = "remainder";
    for (int j = 0; j < du; ++j) {
      Scala body(source);
      env["rem"] = rem;
      target = "unrolls_difference";
      if (j == 0)
        env["difference"] = env.at("subtractor");
      else {
        auto lhs = bit(rem, 2 * w, w);
        auto rhs = bit("divisor", w - 1, 0);
        env["difference"] = name(target, fixed("sub", lhs, rhs));
      }
      body.expect("val less =");
      target = "unrolls_less";
      auto less = expr(body);
      env["less"] = name(target, less);
      target = "unrolls";
      rem = name("unrolls_" + to_string(j), expr(body));
      require(body.peek().empty(), "unexpected divider loop suffix");
      unrolls.push_back(rem);
    }
  }
  void statements(Scala &s) {
    while (!s.take("}")) {
      if (s.take("if(cfg.divEarlyOut)")) {
        if (early) {
          s.expect("{");
          statements(s);
        } else
          s.skipBlock();
      } else if (s.take("if(w % cfg.divUnroll < cfg.divUnroll - 1)")) {
        s.expect("remainder := unrolls(w % cfg.divUnroll)");
        if (w % du < du - 1)
          assign("remainder", unrolls.at(w % du));
      } else if (s.take("when(")) {
        target.clear();
        auto pred = expr(s);
        s.expect("){");
        emit("when (" + pred + ") {");
        statements(s);
        emit("}");
      } else if (s.take("val")) {
        target = s.id();
        s.expect("=");
        if (target == "unrolls") {
          scan(s);
          continue;
        }
        auto v = expr(s);
        env[target] = name(target, v);
      } else {
        if (s.take("if(cfg.divUnroll != 0)"))
          continue;
        if (s.take("if(cfg.mulUnroll != 0)")) {
          if (!mu) {
            s.expect("when (state === s_mul)");
            s.skipBlock();
          }
          continue;
        }
        auto dst = s.ref();
        s.expect(":=");
        target = baseName(dst);
        assign(dst, expr(s));
      }
    }
  }
  void run(const Tree &tree, bool rocket, const fs::path &cpu = {}) {
    if (!cpu.empty()) {
      Scala source(readSource(cpu));
      source.seek("val div = Module(new MulDiv(mulDivParams,width=");
      require(num(source.next()) == w, "divider width mismatch");
      source.expect("))");
    } else if (rocket) {
      Scala core(readSource(tree.rocket / "rocket/RocketCore.scala"));
      core.seek(
          "val div=Module(new MulDiv(if(pipelinedMul) "
          "mulDivParams.copy(mulUnroll=0) else mulDivParams,width=xLen))");
    } else {
      Scala params(readSource(tree.boom / "common/parameters.scala"));
      params.seek(
          "val mulDivParams=boomParams.mulDiv.getOrElse(MulDivParams())");
      Scala units(
          readSource(tree.boom / "exu/execution-units/functional-unit.scala"));
      units.seek("class DivUnit(dataWidth:Int)");
      units.seek(
          "val div=Module(new "
          "freechips.rocketchip.rocket.MulDiv(mulDivParams,width=dataWidth))");
    }
    Scala constants(readSource(tree.rocket / "rocket/Consts.scala"));
    constants.seek("def DW_32 =");
    if (constants.take("false.B"))
      env["DW_32"] = zero;
    else {
      constants.expect("true.B");
      env["DW_32"] = one;
    }
    Scala s(readSource(tree.rocket / "rocket/Multiplier.scala"));
    s.seek("class MulDiv(cfg:MulDivParams,width:Int,nXpr:Int=32) extends "
           "Module {");
    s.seek("val io=IO(new MultiplierIO(width,log2Up(nXpr))) val "
           "w=io.req.bits.in1.getWidth "
           "val mulw=if(cfg.mulUnroll==0) w else "
           "(w+cfg.mulUnroll-1)/cfg.mulUnroll*cfg.mulUnroll "
           "val fastMulW=if(cfg.mulUnroll==0) false else w/2 > cfg.mulUnroll "
           "&& w%(2*cfg.mulUnroll)==0 val");
    vector<string> states;
    while (!s.take("Nil")) {
      states.push_back(s.id());
      s.expect("::");
    }
    s.expect("= Enum(");
    auto n = num(s.next());
    s.expect(")");
    require(n == 8 && states.size() == 8 &&
                std::set<string>(states.begin(), states.end()).size() == 8,
            "unsupported or repeated MulDiv states");
    for (unsigned i = 0; i < states.size(); ++i)
      env[states[i]] = literal(i, 3);
    s.expect("val state = RegInit(");
    auto init = lookup(s.id());
    s.expect(")");
    def("state", "RegInit(U3, clock, reset, " + init + ")");
    env["state"] = "state";
    s.expect("val req = Reg(chiselTypeOf(io.req.bits)) val count = "
             "Reg(UInt(log2Ceil("
             "((cfg.divUnroll != 0).option(w/cfg.divUnroll + 1).toSeq ++"
             "(cfg.mulUnroll != 0).option(mulw/cfg.mulUnroll)).reduce(_ max "
             "_)).W))");
    auto reg = [&](const string &id, const string &t) {
      def(id, "Reg(" + t + ", clock)");
      env[id] = id;
    };
    reg("req", "MultiplierReq");
    reg("count", bits(std::bit_width(
                     unsigned(std::max(w / du + 1, mu ? mulw / mu : 0) - 1))));
    for (int i = 0; i < 5; ++i) {
      s.expect("val");
      auto id = s.id();
      s.expect("=Reg(");
      if (s.take("Bool()"))
        reg(id, "U1");
      else {
        s.expect("Bits(");
        auto width = num(expr(s));
        s.expect(".W)");
        reg(id, bits(width));
      }
      s.expect(")");
    }
    decode(s, tree);
    operands(s);
    statements(s);
    expandPLA(cls.body);
  }
};
} // namespace
void buildDivider(Program &p, const Tree &tree, const Value &core) {
  Divider(p, core).run(tree, core.type == "RocketCoreParams");
}
void buildDivider(Program &p, const Tree &tree, const Value &core,
                  const fs::path &cpu) {
  Divider(p, core).run(tree, false, cpu);
}
} // namespace native::upstream
