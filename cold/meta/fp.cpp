#include "fp.h"
#include "interpreter.h"
#include <bit>
#include <map>

// Evaluate a subset of HardFloat's parameterized modules. Constructor
// arguments and field widths are Scala Ints, while the signal expressions
// produce Chisel operations. The two scopes deliberately remain separate.
namespace native::upstream {
namespace {
using Args = std::map<string, int>;
struct Format {
  int exp, sig;
};
vector<Format> formats(const Value &core) {
  const auto &f = core.at("fpu");
  auto min = f.at("minFLen").asInt();
  require(f.at("divSqrt").asBool() && (min == 32 || min == 16) &&
              f.at("fLen").asInt() == 64,
          "unsupported linked FPU formats");
  if (min == 16)
    return {{5, 11}, {8, 24}, {11, 53}};
  return {{8, 24}, {11, 53}};
}
int atom(Scala &s, const Args &args);
int integer(Scala &s, const Args &args, int min = 1) {
  static const std::map<string_view, int> prec = {
      {"&", 1}, {">>", 2}, {"+", 3}, {"-", 3}, {"*", 4}};
  int64_t v = atom(s, args);
  while (prec.contains(s.peek()) && prec.at(s.peek()) >= min) {
    auto op = s.next();
    int rhs = integer(s, args, prec.at(op) + 1);
    if (op == "*")
      v *= rhs;
    else if (op == "&")
      v &= rhs;
    else if (op == ">>") {
      require(rhs >= 0 && rhs < 32, "invalid width shift");
      v >>= rhs;
    } else
      v += op == "+" ? rhs : -int64_t(rhs);
    require(v >= -65536 && v <= 65536, "HardFloat width expression overflow");
  }
  return int(v);
}
int atom(Scala &s, const Args &args) {
  if (s.take("~"))
    return ~atom(s, args);
  if (s.take("min(")) {
    int left = integer(s, args);
    s.expect(",");
    int right = integer(s, args);
    s.expect(")");
    return std::min(left, right);
  }
  if (s.take("log2Ceil(") || s.take("log2Up(")) {
    auto n = integer(s, args);
    s.expect(")");
    require(n > 0, "log2Ceil requires a positive width");
    return std::bit_width(unsigned(n - 1));
  }
  if (s.take("(")) {
    int v = integer(s, args);
    s.expect(")");
    return v;
  }
  auto id = s.next();
  if ((id == "to" || id == "xt" || id == "yt") && s.take("."))
    id += "." + s.id();
  if (s.peek() == "." && args.contains(id + ".getWidth")) {
    s.expect(".getWidth");
    id += ".getWidth";
  }
  if (args.contains(id))
    return args.at(id);
  require(!id.empty() && id.size() < 6 &&
              id.find_first_not_of("0123456789") == string::npos,
          "unknown HardFloat Int " + id);
  return std::stoi(id);
}

struct Sources {
  const Tree &tree;
  string common, decode;
  explicit Sources(const Tree &t)
      : tree(t), common(readSource(tree.hardfloat / "common.scala")),
        decode(readSource(tree.hardfloat / "rawFloatFromRecFN.scala")) {}
  fs::path file(const string &type) const {
    string unit = type.starts_with("MulAdd")    ? "MulAddRecFN"
                  : type.starts_with("DivSqrt") ? "DivSqrtRecFN_small"
                  : type.starts_with("Round")   ? "RoundAnyRawFNToRecFN"
                                                : type;
    return tree.hardfloat / (unit + ".scala");
  }
  Scala module(const string &type) const {
    Scala s(readSource(file(type)));
    s.seek("class " + type + "(");
    return s;
  }
};

struct Signature {
  Scala s;
  Args args;
  bool clocked;
  string name;
  Signature(const Sources &src, const string &type, const vector<int> &values)
      : s(src.module(type)), name(type) {
    for (size_t i = 0; i < values.size(); ++i) {
      if (i)
        s.expect(",");
      require(args.emplace(s.id(), values[i]).second,
              "duplicate HardFloat parameter");
      s.expect(":Int");
    }
    s.expect(") extends");
    s.take("chisel3.");
    clocked = s.take("Module");
    if (!clocked)
      s.expect("RawModule");
    s.expect("{");
    if (s.take("override def desiredName = s")) {
      auto text = s.next();
      require(text.starts_with('"') && text.ends_with('"'),
              "invalid desiredName");
      name = text.substr(1, text.size() - 2);
      for (const auto &[k, v] : args) {
        string field = "${" + k + "}";
        if (auto at = name.find(field); at != string::npos)
          name.replace(at, field.size(), to_string(v));
      }
      program_detail::name(name);
    }
  }
};

string dataType(Scala &s, const Args &args) {
  if (s.take("Bool()"))
    return "U1";
  bool sign = s.take("SInt");
  if (!sign && !s.take("UInt"))
    s.expect("Bits");
  s.expect("(");
  int width = integer(s, args);
  s.expect(".W)");
  require(width > 0 && width < 65536, "invalid field width");
  return (sign ? "S" : "U") + to_string(width);
}
string rawType(Program &p, const Sources &src, Format f) {
  string id = "NativeRawFloat_" + to_string(f.exp) + "_" + to_string(f.sig);
  if (!p.bundles.contains(id)) {
    Scala s(src.common);
    s.seek(
        "class RawFloat(val expWidth:Int,val sigWidth:Int) extends Bundle {");
    vector<string> fields;
    while (!s.take("}")) {
      s.expect("val");
      auto field = s.id();
      s.expect(":");
      s.id();
      s.expect("=");
      fields.push_back(field + ": " +
                       dataType(s, {{"expWidth", f.exp}, {"sigWidth", f.sig}}));
    }
    record(p, id, fields);
  }
  return id;
}

string compactName(string ref) {
  std::replace(ref.begin(), ref.end(), '.', '_');
  return ref;
}
// Prefixing and naming follow Chisel's source bindings. Keep source order
// for noncommutative primitives and when expanding subroutine calls.
struct Expr {
  Module &m;
  Scala &s;
  Args args;
  std::map<string, string> names;
  string prefix;
  unsigned count = 0;
  string temp(const string &rhs) {
    auto n = numbered(prefix.empty() ? "_T" : "_" + prefix + "_T", count++);
    m.def(n, rhs);
    return n;
  }
  void bind(const string &id, const string &target) {
    prefix = target;
    count = 0;
    auto value = expression();
    if (count && value == numbered("_" + prefix + "_T", count - 1)) {
      auto &line = m.cls.body.back();
      require(line.starts_with("val " + value + " = "),
              "unexpected Chisel val name");
      line.replace(4, value.size(), target);
      value = target;
    }
    names[id] = value;
  }
  string ref(const string &id) const {
    if (names.contains(id))
      return names.at(id);
    return id;
  }
  string uintLiteral(uint64_t v) {
    return to_string(v) + ".U(" +
           to_string(std::max(1, int(std::bit_width(v)))) + ".W)";
  }
  string signedLit(int64_t v) {
    int w = std::bit_width(uint64_t(v < 0 ? ~v : v)) + 1;
    return "(" + to_string(v) + ").S(" + to_string(w) + ".W)";
  }
  string unsignedLit(uint64_t v) {
    if (!s.take("("))
      return uintLiteral(v);
    int w = integer(s, args);
    s.expect(".W)");
    require(w > 0 && w <= 128 && w >= int(std::bit_width(v)),
            "invalid explicit UInt width");
    return to_string(v) + ".U(" + to_string(w) + ".W)";
  }
  string slice(const string &v, int hi, int lo) {
    require(hi >= lo && lo >= 0, "invalid bit slice");
    return temp("bits(" + v + ", " + to_string(hi) + ", " + to_string(lo) +
                ")");
  }
  string shiftLeft(string x, int n) {
    require(n >= 0 && n < 65536, "invalid static shift");
    return temp("shl(" + x + ", " + to_string(n) + ")");
  }
  // Chisel Reverse splits non-power-of-two operands at the largest
  // smaller power of two, using a butterfly for larger regular widths.
  string reverse(string x, unsigned width) {
    require(width && width <= 64, "unsupported mask width");
    if (width == 1)
      return x;
    if (width < 8 || !std::has_single_bit(width)) {
      auto split = std::bit_floor(width - 1);
      auto low = reverse(slice(x, split - 1, 0), split);
      auto high = reverse(slice(x, width - 1, split), width - split);
      return temp("cat(" + low + ", " + high + ")");
    }
    auto mask = uintLiteral(~uint64_t{0} >> (64 - width));
    for (unsigned n = width / 2; n; n /= 2) {
      string bottom = n == width / 2 ? uintLiteral((uint64_t{1} << n) - 1)
                                     : slice(mask, width - n - 1, 0);
      auto left = shiftLeft(bottom, n);
      mask = temp("xor(" + mask + ", " + left + ")");
      auto hi = temp("shr(" + x + ", " + to_string(n) + ")");
      auto rhs = temp("and(" + hi + ", " + mask + ")");
      auto lo = shiftLeft(slice(x, width - n - 1, 0), n);
      auto inv = temp("not(" + mask + ")");
      auto lhs = temp("and(" + lo + ", " + inv + ")");
      x = temp("or(" + rhs + ", " + lhs + ")");
    }
    return x;
  }
  unsigned maskBranches = 0, maskLeaves = 0;
  string lowMask(string input, unsigned width, int top, int bottom) {
    require(width >= 1 && width < 20 && top != bottom,
            "invalid lowMask arguments");
    int values = 1 << width, mid = values / 2;
    if (top < bottom) {
      auto inv = temp("not(" + input + ")");
      return lowMask(inv, width, values - 1 - top, values - 1 - bottom);
    }
    require(top <= values && bottom >= 0, "mask bounds out of range");
    if (values <= 64) {
      auto shift = numbered(prefix + "_shift", maskLeaves++);
      string magnitude = values == 64 ? "18446744073709551616"
                                      : to_string(uint64_t{1} << values);
      m.def(shift, "dshr((-" + magnitude + ").S(" + to_string(values + 1) +
                       ".W), " + input + ")");
      return reverse(slice(shift, values - 1 - bottom, values - top),
                     top - bottom);
    }
    unsigned id = maskBranches++;
    auto msb = numbered(prefix + "_msb", id),
         lsbs = numbered(prefix + "_lsbs", id);
    auto high = to_string(width - 1);
    m.def(msb, "bits(" + input + ", " + high + ", " + high + ")");
    m.def(lsbs, "bits(" + input + ", " + to_string(width - 2) + ", 0)");
    if (mid < top) {
      auto upper =
          lowMask(lsbs, width - 1, top - mid, std::max(0, bottom - mid));
      auto lower = string("0.U(1.W)");
      if (mid > bottom) {
        require(mid - bottom < 64, "mask tail too wide");
        upper = temp("cat(" + upper + ", " +
                     uintLiteral((uint64_t{1} << (mid - bottom)) - 1) + ")");
        lower = lowMask(lsbs, width - 1, mid, bottom);
      }
      return temp("mux(" + msb + ", " + upper + ", " + lower + ")");
    }
    auto low = lowMask(lsbs, width - 1, top, bottom);
    auto inv = temp("not(" + low + ")");
    auto mux = temp("mux(" + msb + ", 0.U(1.W), " + inv + ")");
    return temp("not(" + mux + ")");
  }
  string pack(const string &v, unsigned start, unsigned n, const string &label,
              bool root) {
    if (n == 1)
      return index(v, start);
    auto l = pack(v, start, n / 2, label + "_lo", false);
    auto h = pack(v, start + n / 2, n - n / 2, label + "_hi", false);
    auto op = "cat(" + h + ", " + l + ")";
    if (root)
      return temp(op);
    m.def(label, op);
    return label;
  }
  string reduced(unsigned group) {
    auto input = expression();
    s.expect(")");
    int sig = args.at("sigWidth");
    int width;
    if (group == 4)
      width = prefix == "reduced4CExtra"
                  ? sig + 1 + ((args.at("sigSumWidth") - sig - 1) & 3)
                  : sig + (~sig & 3);
    else
      width = prefix == "notCDom_reduced2AbsSigSum"
                  ? 2 * sig + 3
                  : (sig >> 1) + 1 + ((sig >> 1) & 1);
    unsigned size = (width + group - 1) / group;
    auto v = prefix + "_reducedVec";
    m.def(v, "Wire(" + vec(size) + ")");
    for (unsigned i = 0; i < size; i++) {
      string n = "_" + v + "_" + to_string(i) + "_T";
      m.def(n, "bits(" + input + ", " +
                   to_string(std::min(unsigned(width), group * (i + 1)) - 1) +
                   ", " + to_string(i * group) + ")");
      m.def(n + "_1", "orr(" + n + ")");
      m.assign(index(v, i), n + "_1");
    }
    return pack(v, 0, size, prefix, true);
  }
  // Lambda supplied to DivSqrtRawFN's local computeCycleNum definition.
  enum class Cycle { None, Identity, Equal, AtMost } cycle = Cycle::None;
  string term() {
    if (args.contains("fLen")) {
      if (s.take("maxType.")) {
        auto method = s.id();
        int width = args.at("fLen"), quiet = args.at("sig") - 2;
        if (method == "qNaN") {
          auto value = (uint64_t(7) << (width - 3)) + (uint64_t(1) << quiet);
          return to_string(value) + ".U(" + to_string(width + 1) + ".W)";
        }
        require(method == "isNaN" || method == "isSNaN",
                "unsupported FType method");
        s.expect("(");
        auto value = expression();
        s.expect(")");
        auto isNaN = temp("andr(" + slice(value, width - 1, width - 3) + ")");
        if (method == "isNaN")
          return isNaN;
        auto signaling =
            temp("eq(" + slice(value, quiet, quiet) + ", 0.U(1.W))");
        return temp("and(" + isNaN + ", " + signaling + ")");
      }
      if (s.take("typeTag(")) {
        auto t = s.id();
        require(t == "t" || t == "outType", "unexpected type tag");
        auto index = args.at("formatIndex");
        if (s.take(").U"))
          return uintLiteral(index);
        s.expect(")==0");
        return uintLiteral(index == 0);
      }
      if (s.take("(1<<")) {
        int n = atom(s, args);
        s.expect(").U");
        require(n >= 0 && n < 64, "invalid FType exponent");
        return uintLiteral(uint64_t(1) << n);
      }
    }
    if (cycle != Cycle::None && s.take("f(")) {
      auto value = expression();
      s.expect(")");
      if (cycle == Cycle::Identity)
        return value;
      return temp(string(cycle == Cycle::Equal ? "eq(" : "leq(") + value +
                  ", 1.U(1.W))");
    }
    if (args.contains("options") &&
        s.take("((options & divSqrtOpt_twoBitsPerCycle)")) {
      bool enabled = (args.at("options") & 16) != 0;
      if (!s.take("!=")) {
        s.expect("==");
        enabled = !enabled;
      }
      s.expect("0).B");
      return uintLiteral(enabled);
    }
    if (args.contains("sigWidth")) {
      if (s.take("sigWidth.U"))
        return uintLiteral(args.at("sigWidth"));
      if (s.take("(sigWidth+")) {
        int offset = atom(s, args);
        s.expect(").U");
        return uintLiteral(args.at("sigWidth") + offset);
      }
    }
    if (s.take("(BigInt(")) {
      auto base = atom(s, args);
      s.expect(")<<");
      auto amount = atom(s, args);
      s.expect(")");
      require(base >= 0 && amount >= 0 && amount < 64 &&
                  uint64_t(base) <= (UINT64_MAX >> amount),
              "invalid shifted constant");
      auto value = uint64_t(base) << amount;
      if (s.take(".S")) {
        require(value <= INT64_MAX,
                "shifted constant does not fit signed literal");
        return signedLit(static_cast<int64_t>(value));
      }
      s.expect(".U");
      return unsignedLit(value);
    }
    if (s.take("orReduceBy4("))
      return reduced(4);
    if (s.take("orReduceBy2("))
      return reduced(2);
    if (s.take("Cat(")) {
      auto hi = expression();
      s.expect(",");
      auto lo = expression();
      if (s.take(",")) {
        auto last = expression();
        auto name =
            numbered(prefix + "_hi",
                     args.contains("formatIndex") ? args.at("formatIndex") : 0);
        m.def(name, "cat(" + hi + ", " + lo + ")");
        hi = name;
        lo = last;
      } else if (prefix == "alignedSigC") {
        m.def(prefix + "_hi", "asUInt(" + hi + ")");
        hi = prefix + "_hi";
      }
      s.expect(")");
      return select(temp("cat(" + hi + ", " + lo + ")"));
    }
    if (args.contains("sigSumWidth")) {
      if (s.take("(-(BigInt(1)<<expWidth)+sigWidth+3).S"))
        return signedLit(-(1 << args.at("expWidth")) + args.at("sigWidth") + 3);
      if (s.take("(sigSumWidth-1).U"))
        return uintLiteral(args.at("sigSumWidth") - 1);
      if (s.take("sigWidth.U"))
        return uintLiteral(args.at("sigWidth"));
      if (s.take("sigWidth.S"))
        return signedLit(args.at("sigWidth"));
    }
    if (s.take("Fill(")) {
      int n = integer(s, args);
      require(n >= 1 && n < 128, "unsupported Fill size");
      s.expect(",");
      auto cond = expression();
      s.expect(")");
      unsigned __int128 ones = (static_cast<unsigned __int128>(1) << n) - 1;
      string digits;
      while (ones) {
        digits.insert(digits.begin(), char('0' + ones % 10));
        ones /= 10;
      }
      return temp("mux(" + cond + ", " + digits + ".U(" + to_string(n) +
                  ".W), 0.U(" + to_string(n) + ".W))");
    }
    if (s.take("lowMask(")) {
      auto input = expression();
      s.expect(",");
      int top = integer(s, args);
      s.expect(",");
      int bottom = integer(s, args);
      s.expect(")");
      maskBranches = maskLeaves = 0;
      unsigned width;
      if (args.contains("outExpWidth"))
        width = args.at("outExpWidth") + 1;
      else if (prefix == "reduced4CExtra")
        width = std::bit_width(unsigned(args.at("sigSumWidth") - 1)) - 2;
      else if (prefix == "CDom_reduced4SigExtra")
        width = std::bit_width(unsigned(args.at("sigWidth"))) - 2;
      else
        width = std::bit_width(unsigned(args.at("sigWidth") + 1)) - 1;
      return lowMask(input, width, top, bottom);
    }
    if (s.take("if(")) {
      auto guard = s.id();
      s.expect(")");
      bool takeThen = args.at(guard);
      // These conditional branches consist entirely of pure combinators.
      // Drop operations in the inactive arm, including temporary names.
      auto mark = m.cls.body.size();
      auto seq = count;
      auto yes = expression();
      s.expect("else");
      if (!takeThen) {
        m.cls.body.resize(mark);
        count = seq;
      }
      mark = m.cls.body.size();
      seq = count;
      auto no = expression();
      if (takeThen) {
        m.cls.body.resize(mark);
        count = seq;
      }
      return takeThen ? yes : no;
    }
    if (args.contains("outExpWidth")) {
      if (s.take("((BigInt(1)<<outExpWidth) - (BigInt(1)<<inExpWidth)).S"))
        return signedLit((1 << args.at("outExpWidth")) -
                         (1 << args.at("inExpWidth")));
      if (args.contains(string(s.peek()))) {
        auto value = args.at(s.next());
        if (s.take(".S"))
          return signedLit(value);
        s.expect(".U");
        return unsignedLit(value);
      }
    }

    if (args.contains("intWidth") || args.contains("ieee")) {
      if (s.take("intWidth.U"))
        return uintLiteral(args.at("intWidth"));
      if (s.take("(intWidth -")) {
        int offset = atom(s, args);
        s.expect(").U");
        require(offset <= args.at("intWidth"), "negative UInt literal");
        return uintLiteral(args.at("intWidth") - offset);
      }
      auto initial = s;
      if (s.take("((BigInt(1)<<")) {
        int shift = atom(s, args);
        require(shift >= 0 && shift < 64, "unsupported BigInt shift");
        if (s.take(") - 1).U"))
          return uintLiteral((uint64_t{1} << shift) - 1);
        s = initial;
      }
    }
    if (s.take("~"))
      return temp("not(" + term() + ")");
    if (s.take("-")) {
      auto sub = temp("sub(0.U(1.W), " + term() + ")");
      return temp("tail(" + sub + ", 1)");
    }
    if (s.take("Mux(")) {
      auto cond = expression();
      s.expect(",");
      auto a = expression();
      s.expect(",");
      auto b = expression();
      s.expect(")");
      return select(temp("mux(" + cond + ", " + a + ", " + b + ")"));
    }
    if (s.take("countLeadingZeros(")) {
      auto in = expression();
      s.expect(")");
      unsigned width = args.at("extIntWidth");
      require(width > 1 && width <= 128, "unsupported integer conversion");
      vector<string> lanes;
      for (unsigned i = 0; i < width; i++)
        lanes.push_back(temp("bits(" + in + ", " + to_string(i) + ", " +
                             to_string(i) + ")"));
      auto uint = [](unsigned n) {
        return to_string(n) + ".U(" +
               to_string(std::max(1, int(std::bit_width(n)))) + ".W)";
      };
      auto result = uint(width - 1);
      for (unsigned i = 1; i < width; i++)
        result = temp("mux(" + lanes[i] + ", " + uint(width - 1 - i) + ", " +
                      result + ")");
      return result;
    }
    if (s.take("!"))
      return temp("eq(" + term() + ", 0.U(1.W))");
    if (s.take("(")) {
      auto x = expression();
      s.expect(")");
      return select(x);
    }
    if (s.take("false.B"))
      return "0.U(1.W)";
    if (s.take("true.B"))
      return "1.U(1.W)";
    if (!s.peek().empty() &&
        std::isdigit(static_cast<unsigned char>(s.peek().front()))) {
      unsigned val = atom(s, args);
      if (s.take(".S"))
        return signedLit(val);
      s.expect(".U");
      int w = std::max(1, int(std::bit_width(val)));
      if (s.take("(")) {
        w = integer(s, args);
        s.expect(".W)");
      }
      return to_string(val) + ".U(" + to_string(w) + ".W)";
    }
    if (s.take("isSigNaNRawFloat(")) {
      auto group = ref(s.ref());
      s.expect(")");
      auto sig = args.at("sigWidth");
      auto bit = temp("bits(" + group + ".sig, " + to_string(sig - 2) + ", " +
                      to_string(sig - 2) + ")");
      auto inv = temp("eq(" + bit + ", 0.U(1.W))");
      return temp("and(" + group + ".isNaN, " + inv + ")");
    }
    auto id = ref(s.id());
    return select(id);
  }
  string select(string id) {
    while (s.take(".")) {
      auto field = s.id();
      if (field == "B" && (id == "0.U(1.W)" || id == "1.U(1.W)"))
        return id;
      if (field == "asSInt")
        return temp("asSInt(" + id + ")");
      if (field == "asUInt") {
        if (id == "trialRem" || id == "trialRem2")
          id = temp("asUInt(" + id + ")");
        continue;
      }
      if (field == "andR" || field == "orR")
        return temp(string(field == "andR" ? "andr(" : "orr(") + id + ")");
      if (field == "zext")
        return temp("cvt(" + id + ")");
      id += "." + field;
    }
    if (s.take("(")) {
      int hi = integer(s, args), lo = hi;
      if (s.take(","))
        lo = integer(s, args);
      s.expect(")");
      require(hi >= lo && lo >= 0, "invalid slice");
      auto slice = temp("bits(" + id + ", " + to_string(hi) + ", " +
                        to_string(lo) + ")");
      if (s.take(".andR"))
        return temp("andr(" + slice + ")");
      if (s.take(".orR"))
        return temp("orr(" + slice + ")");
      return select(slice);
    }
    return id;
  }
  string expression(int min = 1) {
    static const std::map<string_view, std::pair<int, string>> ops = {
        {"||", {1, "or"}},  {"|", {1, "or"}},    {"^", {2, "xor"}},
        {"&&", {3, "and"}}, {"&", {3, "and"}},   {"=/=", {4, "neq"}},
        {"===", {4, "eq"}}, {"<=", {5, "leq"}},  {"<", {5, "lt"}},
        {">=", {5, "geq"}}, {"<<", {5, "dshl"}}, {">>", {5, "shr"}},
        {"-", {6, "sub"}},  {"+", {6, "add"}},   {"*", {7, "mul"}},
        {"##", {8, "cat"}}};
    auto val = term();
    while (ops.contains(s.peek())) {
      auto [prec, op] = ops.at(s.peek());
      if (prec < min)
        break;
      s.next();
      if (op == "dshl" && args.contains("ieee") && s.peek() == "1") {
        val = shiftLeft(val, atom(s, args));
        continue;
      }
      if (op == "dshl" && args.contains("fLen")) {
        val = shiftLeft(val, atom(s, args));
        continue;
      }
      if (op == "dshl" &&
          (args.contains("sigSumWidth") || args.contains("options")) &&
          (s.peek() == "(" || s.peek() == "sigWidth" ||
           (!s.peek().empty() &&
            std::isdigit(static_cast<unsigned char>(s.peek()[0]))))) {
        val = shiftLeft(val, atom(s, args));
        continue;
      }
      if (op == "shr") {
        if (s.peek() == "CAlignDist") {
          val = temp("dshr(" + val + ", " + s.next() + ")");
          continue;
        }
        int shift = atom(s, args);
        require(shift >= 0, "negative right shift");
        val = temp("shr(" + val + ", " + to_string(shift) + ")");
        continue;
      }
      if (op == "dshl" && s.peek() == "(" && args.contains("outSigWidth")) {
        val = shiftLeft(val, atom(s, args));
        continue;
      }
      if (op == "dshl" && s.take("(t.")) {
        s.expect("sig + t.exp");
        auto shift = args.at("sigWidth") + args.at("expWidth");
        if (s.take("- 1"))
          --shift;
        s.expect(")");
        val = temp("shl(" + val + ", " + to_string(shift) + ")");
        continue;
      }
      bool truncate = (op == "add" || op == "sub") && !s.take("&");
      auto rhs = expression(prec + 1);
      val = temp(op + "(" + val + ", " + rhs + ")");
      if (truncate) {
        val = temp("tail(" + val + ", 1)");
        if ((op == "sub" &&
             (args.contains("sigSumWidth") || prefix == "trialRem2" ||
              prefix == "nextNotZeroRem_Z_2")) ||
            prefix == "sExpAlignedProd")
          val = temp("asSInt(" + val + ")");
      }
    }
    return val;
  }
};

string raw(Module &m, const Sources &src, Format f, const string &input,
           const string &prefix, bool bind, const string &signedIn = {}) {
  Scala s(signedIn.empty()
              ? src.decode
              : readSource(src.tree.hardfloat / "rawFloatFromIN.scala"));
  if (signedIn.empty())
    s.seek("def apply(expWidth:Int,sigWidth:Int,in:Bits):RawFloat = {");
  else {
    s.seek("def apply(signedIn:Bool,in:Bits):RawFloat = { val expWidth = "
           "log2Up(in.getWidth)+1 val extIntWidth = 1<<(expWidth-1)");
    Scala util(readSource(src.tree.hardfloat / "primitives.scala"));
    util.seek("object countLeadingZeros { def apply(in:UInt): UInt = "
              "PriorityEncoder(in.asBools.reverse) }");
  }
  Expr e{m, s, {{"expWidth", f.exp}, {"sigWidth", f.sig}}, {{"in", input}}, ""};
  if (!signedIn.empty()) {
    e.args["extIntWidth"] = 1 << (f.exp - 1);
    e.args["in.getWidth"] = f.sig;
    e.names["signedIn"] = signedIn;
  }
  string result;
  while (s.take("val")) {
    auto id = s.id();
    s.expect("=");
    if (s.take("Wire(new RawFloat(expWidth,")) {
      s.expect(signedIn.empty() ? "sigWidth))" : "in.getWidth))");
      result = bind ? prefix : prefix + "_" + id;
      m.def(result, "Wire(" + rawType(m.program, src, f) + ")");
      e.names[id] = result;
    } else
      e.bind(id, prefix + "_" + id);
  }
  require(!result.empty(), "missing rawFloatFromRecFN return wire");
  for (;;) {
    auto name = s.id();
    require(e.ref(name) == result, "unknown RawFloat destination");
    if (s.take("}"))
      break;
    s.expect(".");
    auto field = s.id();
    s.expect(":=");
    e.prefix = prefix + "_" + name + "_" + field;
    e.count = 0;
    auto rhs = e.expression();
    m.assign(result + "." + field, rhs);
  }
  return result;
}

// Specialize the Scala Int and Boolean expressions before emitting the
// selected Chisel branches of the common HardFloat rounding function.
void rounding(Expr &e, const Sources &src) {
  auto &s = e.s;
  auto &args = e.args;
  auto &m = e.m;
  Scala constants(src.common);
  constants.seek("def tininess_afterRounding = 1.U");
  e.names["tininess_afterRounding"] = "1.U(1.W)";
  constants.seek(
      "def flRoundOpt_sigMSBitAlwaysZero = 1 "
      "def flRoundOpt_subnormsAlwaysExact = 2 "
      "def flRoundOpt_neverUnderflows = 4 def flRoundOpt_neverOverflows = 8");
  int in = args.at("inExpWidth"), out = args.at("outExpWidth");
  int is = args.at("inSigWidth"), os = args.at("outSigWidth"),
      opt = args.at("options");
  require(in > 1 && in <= 16 && out > 1 && out <= 16 && os > 1 && os <= 64,
          "unsupported rounding format");
  s.expect(
      "val sigMSBitAlwaysZero = ((options & flRoundOpt_sigMSBitAlwaysZero)!=0) "
      "val effectiveInSigWidth = if(sigMSBitAlwaysZero) inSigWidth else "
      "inSigWidth + 1 "
      "val neverUnderflows = ((options & (flRoundOpt_neverUnderflows | "
      "flRoundOpt_subnormsAlwaysExact)) != 0) || (inExpWidth < outExpWidth) "
      "val neverOverflows = ((options & flRoundOpt_neverOverflows)!=0) || "
      "(inExpWidth < outExpWidth)");
  args["sigMSBitAlwaysZero"] = opt & 1;
  args["neverUnderflows"] = (opt & 6) || in < out;
  args["neverOverflows"] = (opt & 8) || in < out;
  s.expect("val outNaNExp = BigInt(7)<<(outExpWidth-2) val outInfExp = "
           "BigInt(6)<<(outExpWidth-2) "
           "val outMaxFiniteExp = outInfExp-1 val outMinNormExp = "
           "(BigInt(1)<<(outExpWidth-1))+2 "
           "val outMinNonzeroExp = outMinNormExp-outSigWidth+1");
  args["outNaNExp"] = 7 << (out - 2);
  args["outInfExp"] = 6 << (out - 2);
  args["outMaxFiniteExp"] = args.at("outInfExp") - 1;
  args["outMinNormExp"] = (1 << (out - 1)) + 2;
  args["outMinNonzeroExp"] = args.at("outMinNormExp") - os + 1;
  Scala masks(readSource(src.tree.hardfloat / "primitives.scala"));
  masks.seek(
      "object lowMask { def "
      "apply(in:UInt,topBound:BigInt,bottomBound:BigInt):UInt = { "
      "require(topBound != bottomBound) val numInVals = BigInt(1)<<in.getWidth "
      "if(topBound<bottomBound) { "
      "lowMask(~in,numInVals-1-topBound,numInVals-1-bottomBound) } else "
      "if(numInVals>64)");
  masks.seek("val shift = (BigInt(-1)<<numInVals.toInt).S>>in "
             "Reverse(shift((numInVals-1-bottomBound).toInt,(numInVals-"
             "topBound).toInt))");
  bool inBlock = false, exact = false;
  while (true) {
    if (s.take("}")) {
      if (!inBlock)
        break;
      inBlock = false;
      if (exact) {
        s.expect("else");
        s.skipBlock();
      }
      continue;
    }
    if (s.take("if(neverOverflows && neverUnderflows && "
               "(effectiveInSigWidth<=outSigWidth))")) {
      exact = args.at("neverOverflows") && args.at("neverUnderflows") &&
              is + !(opt & 1) <= os;
      if (!exact) {
        s.skipBlock();
        s.expect("else");
      }
      s.expect("{");
      inBlock = true;
      continue;
    }
    bool decl = s.take("val");
    auto dst = s.ref();
    s.take(": Bits");
    s.expect(decl ? "=" : ":=");
    if (s.take("Wire(")) {
      auto type = dataType(s, args);
      s.expect(")");
      m.def(dst, "Wire(" + type + ")");
    } else if (s.take("if(inExpWidth < outExpWidth)")) {
      if (in < out)
        e.bind(dst, dst);
      else
        s.seek("(outExpWidth,0).zext");
      s.expect("else if(inExpWidth == outExpWidth)");
      auto equal = s.ref();
      s.expect("else");
      if (in > out)
        e.bind(dst, dst);
      else {
        s.expect("io.in.sExp +& "
                 "((BigInt(1)<<outExpWidth)-(BigInt(1)<<inExpWidth)).S");
        if (in == out)
          e.names[dst] = equal;
      }
    } else if (s.take("if(inSigWidth <= outSigWidth + 2)")) {
      if (is <= os + 2) {
        e.bind(dst, dst);
        s.expect("else (io.in.sig(inSigWidth,inSigWidth-outSigWidth-1) ## "
                 "io.in.sig(inSigWidth-outSigWidth-2,0).orR)");
      } else {
        s.expect("io.in.sig << (outSigWidth-inSigWidth+2) else");
        e.bind(dst, dst);
      }
    } else if (decl)
      e.bind(dst, dst);
    else {
      e.prefix = compactName(dst);
      e.count = 0;
      m.assign(dst, e.expression());
    }
  }
}

void divSqrt(Expr &e, const Sources &src) {
  auto &m = e.m;
  auto &s = e.s;
  Scala defs(src.common);
  defs.seek("def divSqrtOpt_twoBitsPerCycle = 16");
  require(e.args.at("options") == 0, "unsupported division options");
  auto cycleBody = s;
  unsigned level = 0, guards = 0;
  bool hasCycle = false;
  while (true) {
    if (s.take("}")) {
      if (!level)
        return;
      --level;
      m.emit("}");
      continue;
    }
    if (s.take("when(")) {
      e.prefix.clear();
      e.count = guards;
      auto guard = e.expression();
      guards = e.count;
      s.expect(") {");
      m.emit("when (" + guard + ") {");
      level++;
      continue;
    }
    if (s.take("def computeCycleNum(f:UInt=>UInt):UInt =")) {
      require(!hasCycle, "duplicate computeCycleNum");
      cycleBody = s;
      s.skipBlock();
      hasCycle = true;
      continue;
    }
    bool decl = s.take("val");
    auto dst = s.ref();
    s.expect(decl ? "=" : ":=");
    e.prefix = compactName(dst);
    e.count = 0;
    if (decl && s.take("RegInit(")) {
      auto literal = e.expression();
      s.expect(")");
      auto width = literal.substr(literal.find('(') + 1);
      width.resize(width.find('.'));
      m.def(dst, "RegInit(U" + width + ", clock, reset, " + literal + ")");
    } else if (decl && s.take("Reg(")) {
      auto type = dataType(s, e.args);
      s.expect(")");
      m.def(dst, "Reg(" + type + ", clock)");
    } else if (!decl && s.take("computeCycleNum(")) {
      require(hasCycle, "undefined computeCycleNum");
      if (s.take("_ <= 1.U).asBool"))
        e.cycle = Expr::Cycle::AtMost;
      else if (s.take("_ === 1.U).asBool"))
        e.cycle = Expr::Cycle::Equal;
      else {
        s.expect("x => x)");
        e.cycle = Expr::Cycle::Identity;
      }
      auto caller = s;
      s = cycleBody;
      s.expect("{");
      auto value = e.expression();
      s.expect("}");
      if (e.cycle != Expr::Cycle::Identity)
        value = e.slice(value, 0, 0);
      m.assign(dst, value);
      s = std::move(caller);
      e.cycle = Expr::Cycle::None;
    } else if (decl)
      e.bind(dst, dst);
    else
      m.assign(dst, e.expression());
  }
}
// Source specializations share linked children with the surrounding generator.
// Interpret the original constructor including helper methods and nested
// Modules.
void sourceModule(Program &p, const Sources &src, const string &type,
                  const vector<int> &args,
                  const std::map<string, vector<int>> &children = {},
                  const string &alias = "") {
  Signature sig(src, type, args);
  LinkContext links;
  links.symbol = alias.empty() ? sig.name : alias;
  links.sourceNames = true;
  links.dependencies = {src.tree.hardfloat / "common.scala",
                        src.tree.hardfloat / "rawFloatFromRecFN.scala"};
  for (auto &[name, params] : children) {
    auto &child = links.modules[name];
    child.key = Signature(src, name, params).name;
    if (type == "RoundRawFNToRecFN" && args.at(2) != 0)
      child.key += "_Variant2";
    for (int n : params)
      child.arguments.emplace_back(n);
  }
  buildLinked(p, src.file(type), type, sig.args, links);
  p.classes.at(links.symbol).base = sig.name;
}

string mulName(Format f, int latency);
void compile(Program &p, const Sources &src, const string &type,
             const vector<int> &params, const string &suffix = "") {
  std::map<string, string> rawInputs;
  Signature sig(src, type, params);
  auto &s = sig.s;
  auto args = sig.args;
  vector<string> fields;
  s.expect("val io = IO(new Bundle {");
  while (s.take("val")) {
    auto key = s.id();
    s.expect("=");
    string flip;
    if (s.take("Input"))
      flip = "flip ";
    else
      s.expect("Output");
    s.expect("(");
    string t;
    if (s.take("new MulAddRecFN_interIo(expWidth,sigWidth)")) {
      t = mulName({args.at("expWidth"), args.at("sigWidth")}, 2) + "_interIo";
    } else if (s.take("new RawFloat(")) {
      auto exp = integer(s, args);
      s.expect(",");
      auto bits = integer(s, args);
      s.expect(")");
      t = rawType(p, src, {exp, bits});
    } else
      t = dataType(s, args);
    s.expect(")");
    fields.push_back(flip + key + ": " + t);
  }
  s.expect("})");
  auto io = sig.name + suffix + "_Ports";
  record(p, io, fields);
  Module m(p, sig.name + suffix, sig.name, "io", io, sig.clocked, false, true);
  Expr e{m, s, args, {}, ""};
  if (type == "RecFNToIN" || type == "RoundAnyRawFNToRecFN" ||
      type.starts_with("MulAdd")) {
    Scala constants(src.common);
    for (string mode :
         {"near_even", "minMag", "min", "max", "near_maxMag", "odd"}) {
      string key = "round_" + mode;
      constants.seek("def " + key + " =");
      auto lit = constants.next();
      require(lit.size() == 6 && lit.starts_with("\"b") && lit.ends_with('"') &&
                  lit.substr(2, 3).find_first_not_of("01") == string::npos,
              "expected three-bit rounding mode");
      constants.expect(".U(3.W)");
      e.names[key] =
          to_string(std::stoi(lit.substr(2, 3), nullptr, 2)) + ".U(3.W)";
    }
  }
  if (type == "DivSqrtRawFN_small")
    return divSqrt(e, src);
  if (type == "RoundAnyRawFNToRecFN")
    return rounding(e, src);
  if (type.starts_with("MulAdd")) {
    s.expect("val sigSumWidth =");
    args["sigSumWidth"] = integer(s, args);
    require(args.at("sigSumWidth") == 3 * args.at("sigWidth") + 3,
            "unexpected product width");
    e.args = args;
    e.args["extIntWidth"] = args.at("sigWidth") + 2;
    Scala helpers(readSource(src.tree.hardfloat / "primitives.scala"));
    for (int n : {2, 4}) {
      auto stride = to_string(n), mask = to_string(n - 1);
      helpers.seek(
          "object orReduceBy" + stride +
          " { def apply(in:UInt):UInt = { "
          "val reducedWidth=(in.getWidth+" +
          mask + ")>>" + (n == 2 ? "1" : "2") +
          " val reducedVec = Wire(Vec(reducedWidth,Bool()))"
          " for(ix<-0 until reducedWidth-1){ reducedVec(ix):=in(ix*" +
          stride + "+" + mask + ",ix*" + stride +
          ").orR }"
          " reducedVec(reducedWidth-1):=in(in.getWidth-1,(reducedWidth-1)*" +
          stride + ").orR reducedVec.asUInt } }");
    }
  }
  while (!s.take("}")) {
    bool decl = s.take("val");
    auto dst = s.ref();
    s.expect(decl ? "=" : ":=");
    if (decl && s.take("Module(new")) {
      auto cls = s.id();
      s.expect("(");
      vector<int> params;
      do {
        if (s.take("flRoundOpt_sigMSBitAlwaysZero")) {
          s.expect("| flRoundOpt_neverUnderflows");
          params.push_back(5);
        } else if (s.take("intAsRawFloat.expWidth"))
          params.push_back(args.at("intExpWidth"));
        else
          params.push_back(integer(s, args));
      } while (s.take(","));
      s.expect("))");
      Signature child(src, cls, params);
      if (cls.starts_with("Round")) {
        // Resolve the sink from its declared IO.
        auto ports = child.s;
        ports.seek("val in=Input(new RawFloat(");
        auto exp = integer(ports, child.args);
        ports.expect(",");
        auto sig = integer(ports, child.args);
        ports.expect("))");
        rawInputs.emplace(dst + ".io.in", rawType(p, src, {exp, sig}));
      }
      // desiredName omits options. The linked arithmetic is specialized
      // for exactly one choice per caller, even at identical widths.
      require(type == "INToRecFN" && child.args.at("options") == 5,
              "unsupported HardFloat child options in " + type);
      if (cls == "RoundAnyRawFNToRecFN")
        compile(p, src, cls, params);
      m.instantiate(dst, child.name, child.clocked);
    } else if (decl && s.take("rawFloatFromIN(")) {
      auto sign = s.ref();
      s.expect(",");
      auto input = s.ref();
      s.expect(")");
      int width = args.at("intWidth");
      int exp = std::bit_width(unsigned(width - 1)) + 1;
      args["intExpWidth"] = exp;
      e.names[dst] = raw(m, src, {exp, width}, input, dst, true, sign);
    } else if (s.take("rawFloatFromRecFN(")) {
      auto exp = integer(s, args);
      s.expect(",");
      auto bits = integer(s, args);
      s.expect(",");
      auto input = s.ref();
      s.expect(")");
      auto result = raw(m, src, {exp, bits}, input, compactName(dst), decl);
      if (decl)
        e.names[dst] = result;
      else
        m.connect(rawType(p, src, {exp, bits}), dst, result);
    } else if (decl)
      e.bind(dst, dst);
    else {
      e.prefix = compactName(dst);
      e.count = 0;
      auto rhs = e.expression();
      if (dst.ends_with(".io.in"))
        m.connect(rawInputs.at(dst), dst, rhs);
      else
        m.assign(dst, rhs);
    }
    s.take(";");
  }
}

// A chisel3.util.Pipe stage registers the data only on valid cycles and
// always shifts valid. Keep the inferred aggregate shape of each invocation.
string pipeStage(Module &m, const string &dst, const string &valid,
                 const string &input, const string &payload, int stages = 1,
                 bool named = false) {
  require(stages >= 0 && stages <= 64, "invalid Pipe latency");
  string pipe = compactName(dst) + "_";
  auto v = valid, b = input;
  for (int i = 0; i < stages; ++i) {
    pipe += "pipe_";
    m.def(pipe + "v", "RegInit(U1, clock, reset, 0.U(1.W))");
    m.assign(pipe + "v", v);
    m.def(pipe + "b", "Reg(" + payload + ", clock)");
    m.emit("when (" + v + ") {");
    m.assign(pipe + "b", b);
    m.emit("}");
    v = pipe + "v";
    b = pipe + "b";
  }
  auto out = named ? dst : pipe + "out";
  string wrapper = "NativeValid_" + payload;
  if (!m.program.bundles.contains(wrapper))
    record(m.program, wrapper, {"valid: U1", "bits: " + payload});
  m.def(out, "Wire(" + wrapper + ")");
  m.assign(out + ".valid", v);
  m.assign(out + ".bits", b);
  return out;
}

string mulName(Format f, int latency) {
  return "MulAddRecFNPipe_l" + to_string(latency) + "_e" + to_string(f.exp) +
         "_s" + to_string(f.sig);
}

void pipelineTypes(Program &p, const Sources &src, Format f, int latency) {
  Args args{{"expWidth", f.exp}, {"sigWidth", f.sig}};
  auto inter = src.module("MulAddRecFN_interIo");
  inter.expect("expWidth:Int,sigWidth:Int) extends Bundle {");
  vector<string> recordFields;
  while (inter.take("val")) {
    auto key = inter.id();
    inter.expect("=");
    recordFields.push_back(key + ": " + dataType(inter, args));
  }
  inter.expect("}");
  record(p, mulName(f, latency) + "_interIo", recordFields);
}
void mulPipe(Program &p, const Sources &src, Format f, int latency) {
  LinkContext links;
  links.symbol = mulName(f, latency);
  links.sourceNames = true;
  links.dependencies = {src.tree.chisel / "util/Valid.scala"};
  for (string child : {"MulAddRecFNToRaw_preMul", "MulAddRecFNToRaw_postMul",
                       "RoundRawFNToRecFN"}) {
    vector<int> args{f.exp, f.sig};
    if (child == "RoundRawFNToRecFN")
      args.push_back(0);
    auto &link = links.modules[child];
    link.key = Signature(src, child, args).name;
    for (auto val : args)
      link.arguments.emplace_back(val);
  }
  buildLinked(p, src.tree.rocket / "tile/FPU.scala", "MulAddRecFNPipe",
              {{"latency", latency}, {"expWidth", f.exp}, {"sigWidth", f.sig}},
              links);
}

string fmaName(Format f, int latency) {
  return "FPUFMAPipe_l" + to_string(latency) + "_f" + to_string(f.exp + f.sig);
}

int fmaLatency(const Value &core, Format f) {
  int n = core.at("fpu").at(f.exp == 8 ? "sfmaLatency" : "dfmaLatency").asInt();
  require(n >= 3 && n <= 64, "unsupported FPU pipeline latency");
  return n;
}

// Recoding IEEE values invokes the same HardFloat helpers, once
// for each format. Chisel shares one namespace for the inlined definitions.
struct InlineScope {
  std::map<string, unsigned> next;
  void bind(Expr &e, const string &name, const string &prefix) {
    auto target = numbered(prefix, next[prefix]++);
    e.prefix = prefix;
    auto &start = next["_" + prefix + "_T"];
    e.count = start;
    auto val = e.expression();
    if (e.count > start && val == numbered("_" + prefix + "_T", e.count - 1)) {
      auto &last = e.m.cls.body.back();
      require(last.starts_with("val " + val + " = "),
              "invalid inlined binding");
      last.replace(4, val.size(), target);
      --e.count;
      val = target;
    }
    start = e.count;
    e.names[name] = val;
  }
  string recode(Expr &outer, const Sources &src, Format f,
                const string &input) {
    Scala s(readSource(src.tree.hardfloat / "rawFloatFromFN.scala"));
    s.seek("def apply(expWidth:Int,sigWidth:Int,in:Bits) = {");
    Expr e{outer.m,
           s,
           {{"expWidth", f.exp},
            {"sigWidth", f.sig},
            {"extIntWidth", f.sig - 1},
            {"ieee", 1}},
           {{"in", input}},
           ""};
    auto base = outer.prefix + "_rawIn";
    string result;
    while (s.take("val")) {
      auto id = s.id();
      s.expect("=");
      if (s.take("Wire(new RawFloat(expWidth,sigWidth))")) {
        result = numbered(base, next[base]++);
        e.m.def(result, "Wire(" + rawType(e.m.program, src, f) + ")");
        e.names[id] = result;
        break;
      }
      bind(e, id, base + "_" + id);
    }
    require(!result.empty(), "missing rawFloatFromFN result");
    while (s.take("out.")) {
      auto field = s.id();
      s.expect(":=");
      e.prefix = base + "_out_" + field;
      auto &n = next["_" + e.prefix + "_T"];
      e.count = n;
      e.m.assign(result + "." + field, e.expression());
      n = e.count;
    }
    s.expect("out }");
    Scala r(readSource(src.tree.hardfloat / "recFNFromFN.scala"));
    r.seek("val rawIn = rawFloatFromFN(expWidth,sigWidth,in)");
    Expr combine{e.m,          r,          e.args, {{"rawIn", result}},
                 outer.prefix, outer.count};
    auto value = combine.expression();
    r.expect("}");
    outer.count = combine.count;
    return value;
  }
};

string joinBits(Module &m, const vector<string> &values, unsigned begin,
                unsigned end, const string &name, unsigned index = 0) {
  require(end > begin, "empty Cat");
  if (end - begin == 1)
    return values[begin];
  auto mid = begin + (end - begin + 1) / 2;
  auto lo = joinBits(m, values, mid, end, name + "_lo", index);
  auto hi = joinBits(m, values, begin, mid, name + "_hi", index);
  auto target = numbered(name, index);
  m.def(target, "cat(" + hi + ", " + lo + ")");
  return target;
}

string sanitize(Expr &e, const string &input, Format f, const string &prefix,
                string target = {}, unsigned instance = 0) {
  int width = f.sig + f.exp;
  uint64_t mask = (uint64_t{1} << (f.sig - 1)) | (uint64_t{1} << (width - 4));
  auto masked = prefix + "_maskedNaN";
  auto temp = numbered("_" + masked + "_T", instance);
  masked = numbered(masked, instance);
  e.m.def(temp,
          "not(" + to_string(mask) + ".U(" + to_string(width + 1) + ".W))");
  e.m.def(masked, "and(" + input + ", " + temp + ")");
  e.prefix = prefix;
  e.count = 2 * instance;
  auto isNaN = e.temp("andr(" + e.slice(input, width - 1, width - 3) + ")");
  auto mux = "mux(" + isNaN + ", " + masked + ", " + input + ")";
  if (target.empty())
    return e.temp(mux);
  e.m.def(target, mux);
  return target;
}

void intToFP(Program &p, const Sources &src, Scala s, const vector<Format> &fs,
             int latency) {
  s.seek("def recode(x: UInt) = hardfloat.recFNFromFN(exp, sig, x)");
  s.seek("val minXLen =");
  int minXLen = integer(s, {});
  s.expect("val nIntTypes=log2Ceil(xLen/minXLen)+1");
  require(minXLen == 32, "unsupported integer conversion widths");
  s.seek("def typeTag(t:FType)=floatTypes.indexOf(t)");
  s.seek("private def box(x:UInt,xt:FType,y:UInt,yt:FType):UInt = { "
         "require(xt.ieeeWidth == 2 * yt.ieeeWidth) "
         "val swizzledNaN = Cat(");
  auto box = s;
  s.seek("def recode(x:UInt,tag:UInt):UInt = { def helper(x:UInt,t:FType):UInt "
         "= { "
         "if(typeTag(t)==0){t.recode(x)} else {val prevT = prevType(t) "
         "box(t.recode(x),t,helper(x,prevT),prevT)} } "
         "val boxes = floatTypes.map(t => "
         "((BigInt(1)<<maxType.ieeeWidth)-(BigInt(1)<<t.ieeeWidth)).U) "
         "helper(boxes(tag)|x,maxType) }");
  s.seek("class IntToFP(val latency:Int)(implicit p:Parameters) extends "
         "FPUModule()(p) { "
         "val io = IO(new Bundle {val in=Flipped(Valid(new IntToFPInput)) val "
         "out=Valid(new FPResult)}) "
         "val in=Pipe(io.in) val tag=");
  auto tag = s.ref();
  s.expect("val mux=Wire(new FPResult) mux.exc:=");
  record(p, "IntToFP_Ports",
         {"flip in: Valid_IntToFPInput", "out: Valid_FPResult"});
  Module m(p, "IntToFP", "IntToFP", "io", "IntToFP_Ports");
  pipeStage(m, "in", "io.in.valid", "io.in.bits", "IntToFPInput", 1, true);
  m.def("mux", "Wire(FPResult)");
  Expr e{m, s, {}, {}, "mux_exc"};
  m.assign("mux.exc", e.expression());
  s.expect("mux.data := recode(");
  auto srcBits = s.ref();
  s.expect(",tag)");
  // Scala Seq.apply with a dynamic UInt pads the selection tree to
  // a power of two by repeating the last element. Truncate the index
  // only when its width exceeds the required number of bits.
  auto idx = [&](string prefix, unsigned which, unsigned start,
                 const vector<string> &choices) {
    string selector = tag;
    if (choices.size() == 2) {
      auto trunc = prefix + "_truncIdx",
           raw = numbered("_" + trunc + "_T", which);
      selector = numbered(trunc, which);
      m.def(raw, "or(" + tag + ", 0.U(1.W))");
      m.def(selector, "bits(" + raw + ", 0, 0)");
    }
    e.prefix = prefix;
    e.count = start;
    auto selected = choices.front();
    for (size_t i = 1; i < std::bit_ceil(choices.size()); ++i) {
      auto test = e.temp("eq(" + selector + ", " + e.uintLiteral(i) + ")");
      selected = e.temp("mux(" + test + ", " +
                        choices[std::min(i, choices.size() - 1)] + ", " +
                        selected + ")");
    }
    return selected;
  };
  vector<string> masks;
  for (auto f : fs) {
    auto width = f.exp + f.sig;
    masks.push_back(e.uintLiteral(width == 64 ? 0 : UINT64_MAX << width));
  }
  auto fill = idx("mux_data", 0, 0, masks);
  auto bits = e.temp("or(" + fill + ", " + srcBits + ")");
  // Evaluate recode.helper recursively, in Scala evaluation order:
  // first recode each format from largest to smallest, then box the
  // result of the inner call into the next larger format.
  InlineScope scope;
  vector<string> recoded(fs.size());
  for (size_t i = fs.size(); i-- > 0;)
    recoded[i] = scope.recode(e, src, fs[i], bits);
  auto y = recoded.front();
  unsigned boxSerial = 0;
  for (size_t i = 1; i < fs.size(); ++i) {
    auto wide = fs[i], narrow = fs[i - 1];
    int w = wide.exp + wide.sig, n = narrow.exp + narrow.sig;
    require(w == 2 * n, "incompatible NaN boxing widths");
    auto x = recoded[i];
    auto body = box;
    Expr concat{m,
                body,
                {{"xt.sig", wide.sig},
                 {"xt.exp", wide.exp},
                 {"yt.recodedWidth", n + 1}},
                {{"x", x}, {"y", y}},
                "mux_data_swizzledNaN",
                boxSerial};
    vector<string> pieces;
    do {
      pieces.push_back(concat.expression());
    } while (body.take(","));
    body.expect(") Mux(xt.isNaN(x),swizzledNaN,x) }");
    boxSerial = concat.count;
    auto swizzled = joinBits(m, pieces, 0, pieces.size(), concat.prefix, i - 1);
    auto nan = e.temp("andr(" + e.slice(x, w - 1, w - 3) + ")");
    y = e.temp("mux(" + nan + ", " + swizzled + ", " + x + ")");
  }
  m.assign("mux.data", y);
  auto used = e.count;
  s.expect("val intValue = { val res = WireDefault(");
  e.prefix = "intValue_res";
  e.count = 0;
  auto init = e.expression();
  m.def("intValue_res", "Wire(S)");
  m.assign("intValue_res", init);
  s.expect(") for(i <- 0 until nIntTypes-1){ val "
           "smallInt=in.bits.in1((minXLen<<i)-1,0) "
           "when(in.bits.typ.extract(log2Ceil(nIntTypes),1) === i.U){res:=");
  m.def("intValue_smallInt",
        "bits(in.bits.in1, " + to_string(minXLen - 1) + ", 0)");
  m.def("_intValue_T", "bits(in.bits.typ, 1, 1)");
  m.def("_intValue_T_1", "eq(_intValue_T, 0.U(1.W))");
  m.emit("when (_intValue_T_1) {");
  e.names["smallInt"] = "intValue_smallInt";
  m.assign("intValue_res", e.expression());
  m.emit("}");
  s.expect("} } res.asUInt } when(");
  m.def("intValue", "asUInt(intValue_res)");
  m.emit("when (" + e.expression() + ") {");
  s.expect("){ val i2fResults = for(t <- floatTypes) yield {");
  auto body = s;
  vector<string> data, exc;
  unsigned seq = 0;
  for (auto f : fs) {
    s = body;
    s.expect("val i2f=Module(new hardfloat.INToRecFN(xLen,t.exp,t.sig))");
    auto id = numbered("i2fResults_i2f", data.size());
    m.instantiate(
        id, "INToRecFN_i64_e" + to_string(f.exp) + "_s" + to_string(f.sig),
        false);
    for (auto field : {"signedIn", "in", "roundingMode"}) {
      s.expect(string("i2f.io.") + field + ":=");
      e.prefix = string("i2fResults_i2f_io_") + field;
      e.count = seq;
      m.assign(id + ".io." + field, e.expression());
      seq = e.count;
    }
    s.expect("i2f.io.detectTininess:=hardfloat.consts.tininess_afterRounding "
             "(sanitizeNaN(i2f.io.out,t),i2f.io.exceptionFlags) }");
    m.assign(id + ".io.detectTininess", "1.U(1.W)");
    auto value = id + ".io.out";
    if (!data.empty())
      value = sanitize(e, value, f, "i2fResults",
                       "i2fResults_" + to_string(data.size()) + "_1",
                       data.size() - 1);
    data.push_back(value);
    exc.push_back(id + ".io.exceptionFlags");
  }
  s.expect(
      "val (data,exc) = i2fResults.unzip val "
      "dataPadded=data.init.map(d=>Cat(data.last>>d.getWidth,d)) :+ data.last "
      "mux.data:=dataPadded(tag) mux.exc:=exc(tag) } io.out <> "
      "Pipe(in.valid,mux,latency-1) }");
  for (size_t i = 0; i + 1 < data.size(); ++i) {
    auto t = numbered("_dataPadded_T", i), item = "dataPadded_" + to_string(i);
    m.def(t, "shr(" + data.back() + ", " +
                 to_string(fs[i].exp + fs[i].sig + 1) + ")");
    m.def(item, "cat(" + t + ", " + data[i] + ")");
    data[i] = item;
  }
  m.assign("mux.data", idx("mux_data", 1, used, data));
  m.assign("mux.exc", idx("mux_exc", 0, 0, exc));
  m.emit("}");
  m.assign("io.out",
           pipeStage(m, "io.out", "in.valid", "mux", "FPResult", latency - 1));
}

void fmaPipe(Program &p, const Sources &src, Scala s, Format f, int latency,
             int minWidth) {
  auto name = fmaName(f, latency);
  int width = f.exp + f.sig;
  s.seek("def sanitizeNaN(x: UInt,t:FType): UInt = { if(typeTag(t) == 0) "
         "{ x } else { val maskedNaN = x & ~((BigInt(1) << (t.sig-1)) | "
         "(BigInt(1) << (t.sig+t.exp-4))).U(t.recodedWidth.W) "
         "Mux(t.isNaN(x),maskedNaN,x) } }");
  s.seek("class FPUFMAPipe(val latency:Int,val t:FType)(implicit p:Parameters)"
         "extends FPUModule()(p) { override def desiredName = s"
         "\"FPUFMAPipe_l${latency}_f${t.ieeeWidth}\" require(latency>0)"
         "val io = IO(new Bundle { val in = Flipped(Valid(new FPInput)) "
         "val out = Valid(new FPResult) })");
  record(p, name + "_Ports", {"flip in: Valid_FPInput", "out: Valid_FPResult"});
  Module m(p, name, name, "io", name + "_Ports");
  Expr e{m, s, {{"expWidth", f.exp}, {"sigWidth", f.sig}}, {}, ""};
  s.expect("val valid = RegNext(");
  m.def("valid", "Reg(U1, clock)");
  m.assign("valid", s.ref());
  s.expect(") val in = Reg(new FPInput) when(");
  m.def("in", "Reg(FPInput, clock)");
  m.emit("when (" + s.ref() + ") {");
  s.expect(") {");
  while (s.take("val")) {
    auto id = s.id();
    s.expect("=");
    e.bind(id, id);
  }
  auto connect = [&] {
    auto dst = s.ref();
    s.expect(":=");
    auto input = s.ref();
    if (input == "hardfloat.consts.tininess_afterRounding") {
      Scala constants(src.common);
      constants.seek("def tininess_afterRounding = 1.U");
      input = "1.U(1.W)";
    }
    m.assign(dst, e.ref(input));
  };
  connect();
  while (s.take("when(")) {
    e.prefix.clear();
    e.count = 0;
    auto cond = e.expression();
    s.expect(") {");
    m.emit("when (" + cond + ") {");
    connect();
    s.expect("}");
    m.emit("}");
  }
  s.expect("}");
  m.emit("}");
  s.expect(
      "val fma = Module(new MulAddRecFNPipe((latency-1) min 2,t.exp,t.sig))");
  m.instantiate("fma", mulName(f, std::min(latency - 1, 2)));
  while (s.peek() == "fma")
    connect();
  s.expect("val res = Wire(new FPResult) res.data := sanitizeNaN(");
  m.def("res", "Wire(FPResult)");
  auto value = s.ref();
  s.expect(",t)");
  if (width != minWidth)
    value = sanitize(e, value, f, "res_data");
  m.assign("res.data", value);
  connect();
  s.expect("io.out := Pipe(");
  auto valid = s.ref();
  s.expect(",");
  auto payload = s.ref();
  s.expect(",(latency-3) max 0) }");
  m.assign("io.out",
           pipeStage(m, "io.out", valid, payload, "FPResult", latency - 3));
}
// The BOOM wrapper pads all FP units to dfmaLatency. Rocket's FPToFP
// implements sign injection, min/max and conversion among enabled formats.
void fpToFP(Program &p, Scala s, const vector<Format> &fs, int latency) {
  auto from = fs.back();
  s.seek("def qNaN = ((BigInt(7) << (exp + sig - 3)) + (BigInt(1) << (sig - "
         "2))).U(recodedWidth.W)"
         "def isNaN(x: UInt) = x(sig + exp - 1, sig + exp - 3).andR "
         "def isSNaN(x: UInt) = isNaN(x) && !x(sig - 2)");
  s.seek("def unsafeConvert(x: UInt, to: FType) = if (this == to) x else {");
  Scala convert = s;
  s.seek("class FPToFP(val latency:Int)(implicit p:Parameters) extends "
         "FPUModule()(p) {"
         "val io = IO(new Bundle { val in = Flipped(Valid(new FPInput)) "
         "val out = Valid(new FPResult) val lt = Input(Bool()) }) val in = "
         "Pipe(io.in)");
  record(p, "FPToFP_Ports",
         {"flip in: Valid_FPInput", "out: Valid_FPResult", "flip lt: U1"});
  Module m(p, "FPToFP", "FPToFP", "io", "FPToFP_Ports");
  pipeStage(m, "in", "io.in.valid", "io.in.bits", "FPInput", 1, true);
  const int width = from.exp + from.sig;
  Expr e{m, s, {{"fLen", width}, {"sig", from.sig}, {"exp", from.exp}}, {}, ""};
  auto bindings = [](Expr &ex, string prefix) {
    while (ex.s.take("val")) {
      auto name = ex.s.id();
      ex.s.expect("=");
      ex.bind(name, prefix + name);
    }
  };
  auto assign = [&](unsigned start = 0) {
    auto dest = s.ref();
    s.expect(":=");
    if (dest.starts_with("narrower."))
      dest = e.ref("narrower") + dest.substr(8);
    e.count = start;
    e.prefix = compactName(dest);
    m.assign(dest, e.expression());
    return e.count;
  };
  for (int i = 0; i < 2; ++i) {
    s.expect("val");
    auto id = s.id();
    s.expect("=");
    e.bind(id, id);
  }
  s.expect("val fsgnjMux = Wire(new FPResult)");
  m.def("fsgnjMux", "Wire(FPResult)");
  assign();
  assign();
  unsigned conditions = 0;
  auto when = [&] {
    s.expect("when(");
    e.prefix = "";
    e.count = conditions;
    m.emit("when (" + e.expression() + ") {");
    conditions = e.count;
    s.expect("){");
  };
  auto end = [&] {
    s.expect("}");
    m.emit("}");
  };
  when();
  bindings(e, "");
  auto flags = assign();
  assign();
  end();
  for (int i = 0; i < 2; ++i) {
    s.expect("val");
    auto name = s.id();
    s.expect("=");
    e.names[name] = s.ref();
  }
  s.expect("val mux = WireDefault(fsgnjMux) for(t <- floatTypes.init){");
  m.def("mux", "Wire(FPResult)");
  m.assign("mux", "fsgnjMux");
  // Elaborate floatTypes.init with shared inlined names in declaration order.
  auto first = s, unsafe = convert;
  unsigned muxIndex = 0;
  InlineScope scope;
  for (size_t j = 0; j + 1 < fs.size(); ++j) {
    s = first;
    convert = unsafe;
    auto to = fs[j];
    e.args["formatIndex"] = j;
    e.args["to.sig"] = to.sig;
    e.args["to.exp"] = to.exp;
    when();
    s.expect("mux.data := Cat(fsgnjMux.data >> t.recodedWidth, "
             "maxType.unsafeConvert(");
    e.prefix = "mux_data";
    e.count = muxIndex;
    auto shift = to_string(to.sig + to.exp + 1);
    auto hi = e.temp("shr(fsgnjMux.data, " + shift + ")");
    Expr c{m, convert, e.args, {{"x", s.ref()}}, ""};
    s.expect(", t))");
    for (int i = 0; i < 4; ++i) {
      convert.expect("val");
      auto name = convert.id();
      convert.expect("=");
      scope.bind(c, name, "mux_data_" + name);
    }
    convert.expect("val expOut = {");
    while (convert.take("val")) {
      auto name = convert.id();
      convert.expect("=");
      scope.bind(c, name, "mux_data_expOut_" + name);
    }
    scope.bind(c, "expOut", "mux_data_expOut");
    convert.expect("}");
    c.prefix = e.prefix;
    c.count = e.count;
    auto lo = c.expression();
    convert.expect("}");
    m.assign("mux.data", c.temp("cat(" + hi + ", " + lo + ")"));
    muxIndex = c.count;
    end();
  }
  s.expect("}");
  when();
  s.expect("if(floatTypes.size > 1){");
  bindings(e, "");
  assign();
  assign(flags);
  s.expect("for(outType <- floatTypes.init)");
  auto narrow = s;
  for (size_t i = 0; i + 1 < fs.size(); ++i) {
    s = narrow;
    auto to = fs[i];
    e.args["formatIndex"] = i;
    when();
    s.expect(
        "val narrower = Module(new "
        "hardfloat.RecFNToRecFN(maxType.exp,maxType.sig,outType.exp,outType."
        "sig))");
    auto id = numbered("narrower", i);
    e.names["narrower"] = id;
    m.instantiate(
        id, i ? "RecFNToRecFN_Variant" + to_string(i + 1) : "RecFNToRecFN",
        false);
    assign();
    assign();
    s.expect(
        "narrower.io.detectTininess := hardfloat.consts.tininess_afterRounding "
        "val narrowed = sanitizeNaN(narrower.io.out,outType)");
    m.assign(id + ".io.detectTininess", "1.U(1.W)");
    auto out = id + ".io.out";
    e.names["narrowed"] =
        i ? sanitize(e, out, to, "narrowed", "narrowed") : out;
    e.args["narrowed.getWidth"] = to.sig + to.exp + 1;
    muxIndex = assign(muxIndex);
    assign();
    end();
  }
  s.expect("}");
  end();
  s.expect("io.out <> Pipe(in.valid,mux,latency-1) }");
  m.assign("io.out",
           pipeStage(m, "io.out", "in.valid", "mux", "FPResult", latency - 1));
}
} // namespace

void fpClasses(std::set<string> &keys, const Value &core, bool smallDiv) {
  auto roundingClass = [&](int ie, int is, Format f) {
    keys.insert("RoundAnyRawFNToRecFN_ie" + to_string(ie) + "_is" +
                to_string(is) + "_oe" + to_string(f.exp) + "_os" +
                to_string(f.sig));
  };
  auto fs = formats(core);
  for (size_t i = 0; i + 1 < fs.size(); ++i) {
    roundingClass(fs.back().exp, fs.back().sig, fs[i]);
    keys.insert(i ? "RecFNToRecFN_Variant" + to_string(i + 1) : "RecFNToRecFN");
  }
  for (auto f : fs) {
    roundingClass(7, 64, f);
    roundingClass(f.exp, f.sig + 2, f);
    auto suffix = "_e" + to_string(f.exp) + "_s" + to_string(f.sig);
    auto latency = fmaLatency(core, f);
    keys.insert(fmaName(f, latency));
    keys.insert(mulName(f, std::min(latency - 1, 2)));
    keys.insert("MulAddRecFNToRaw_preMul" + suffix);
    keys.insert("MulAddRecFNToRaw_postMul" + suffix);
    keys.insert("INToRecFN_i64" + suffix);
    keys.insert("RoundRawFNToRecFN" + suffix);
    if (smallDiv)
      for (auto id : {"DivSqrtRecFM_small", "DivSqrtRecFMToRaw_small",
                      "DivSqrtRawFN_small"})
        keys.insert(id + suffix);
  }
  for (int width : {32, 64})
    keys.insert("RecFNToIN_e11_s53_i" + to_string(width));
  if (!smallDiv)
    keys.insert({"RecFNToRecFN_Variant2",
                 "RoundAnyRawFNToRecFN_ie8_is24_oe11_os53",
                 "RoundRawFNToRecFN_e11_s53_Variant2",
                 "RoundAnyRawFNToRecFN_ie11_is55_oe11_os53_Variant2", "Mul54",
                 "DivSqrtRecF64", "DivSqrtRecF64_mulAddZ31",
                 "DivSqrtRecF64ToRaw_mulAddZ31"});
  keys.insert("CompareRecFN");
  keys.insert("FPToFP");
  keys.insert("IntToFP");
}
void buildFP(Program &p, const Tree &tree, const Value &core, bool smallDiv) {
  buildFP(p, tree, core, smallDiv, {});
}
void buildFP(Program &p, const Tree &tree, const Value &core, bool smallDiv,
             const fs::path &shuttle) {
  Sources src(tree);
  Scala common(src.common);
  common.seek("def flRoundOpt_sigMSBitAlwaysZero = 1");
  common.seek("def flRoundOpt_neverUnderflows = 4");
  common.seek("object isSigNaNRawFloat { def apply(in:RawFloat):Bool = "
              "in.isNaN && !in.sig(in.sigWidth - 2) }");
  Scala fpu(readSource(tree.rocket / "tile/FPU.scala"));
  auto fpConvert = fpu;
  fpu.seek("def isNaN(x: UInt) = x(sig + exp - 1, sig + exp - 3).andR");
  fpu.seek("object FType { val H = new FType(5,11) val S = new FType(8,24) "
           "val D = new FType(11,53) val all = List(H,S,D) }");
  auto pipes = fpu;
  fpu.seek("new hardfloat.CompareRecFN(maxExpWidth, maxSigWidth)");
  fpu.seek("new hardfloat.RecFNToIN(maxExpWidth,maxSigWidth,xLen)");
  fpu.seek("val w = minXLen << i");
  fpu.seek("new hardfloat.RecFNToIN(maxExpWidth,maxSigWidth,w)");
  fpu.seek("new hardfloat.INToRecFN(xLen, t.exp, t.sig)");
  fpu.seek("new hardfloat.RecFNToRecFN(maxType.exp, maxType.sig, outType.exp, "
           "outType.sig)");
  const bool rocket = core.type == "RocketCoreParams";
  auto fdiv = fpu;
  if (!shuttle.empty()) {
    Scala wrapper(readSource(shuttle / "exu/FPU.scala"));
    wrapper.seek("val latency = tileParams.core.fpu.get.dfmaLatency");
    for (auto format : {"D", "S", "H"})
      wrapper.seek(string("new FPUFMAPipe(latency, FType.") + format + ")");
    wrapper.seek("new IntToFP(latency)");
    wrapper.seek("new FPToFP(latency)");
    fdiv = Scala(readSource(shuttle / "exu/Core.scala"));
  } else if (rocket) {
    auto units = fpu;
    units.seek("val ifpu = Module(new IntToFP(cfg.ifpuLatency))");
    units.seek("val fpmu = Module(new FPToFP(cfg.fpmuLatency))");
  } else {
    Scala functional(
        readSource(tree.boom / "exu/execution-units/functional-unit.scala"));
    functional.seek("val ifpu = Module(new tile.IntToFP(intToFpLatency))");
    Scala wrapper(readSource(tree.boom / "exu/execution-units/fpu.scala"));
    wrapper.seek("val fpu_latency = dfmaLatency");
    wrapper.seek("val fpmu = Module(new tile.FPToFP(fpu_latency))");
    fdiv = Scala(readSource(tree.boom / "exu/execution-units/fdiv.scala"));
  }
  fdiv.seek(smallDiv ? "new hardfloat.DivSqrtRecFN_small(t.exp, t.sig, 0)"
                     : "new hardfloat.DivSqrtRecF64)");
  fpu.seek("new FPUFMAPipe(cfg.sfmaLatency, FType.S)");
  fpu.seek("new FPUFMAPipe(cfg.dfmaLatency, FType.D)");
  auto fs = formats(core);
  require(fs.size() == 2 || !shuttle.empty(),
          "unsupported half-precision conversion path");
  if (!smallDiv) {
    Scala convert(readSource(tree.boom / "exu/execution-units/fdiv.scala"));
    convert.seek("new "
                 "hardfloat.RecFNToRecFN(inExpWidth=8,inSigWidth=24,"
                 "outExpWidth=11,outSigWidth=53)");
    vector<int> wider{8, 24, 11, 53, 1};
    compile(p, src, "RoundAnyRawFNToRecFN", wider);
    sourceModule(p, src, "RecFNToRecFN", {8, 24, 11, 53},
                 {{"RoundAnyRawFNToRecFN", wider}}, "RecFNToRecFN_Variant2");
    auto raw = tree.hardfloat / "DivSqrtRecF64_mulAddZ31.scala";
    auto div = tree.hardfloat / "DivSqrtRecF64.scala";
    Scala roundSource(readSource(raw));
    roundSource.seek(
        "new RoundRawFNToRecFN(11,53,flRoundOpt_sigMSBitAlwaysZero)");
    vector<int> unshifted{11, 55, 11, 53, 1};
    compile(p, src, "RoundAnyRawFNToRecFN", unshifted, "_Variant2");
    sourceModule(p, src, "RoundRawFNToRecFN", {11, 53, 1},
                 {{"RoundAnyRawFNToRecFN", unshifted}},
                 "RoundRawFNToRecFN_e11_s53_Variant2");
    LinkContext links;
    links.sourceNames = true;
    links.symbol = "Mul54";
    buildLinked(p, div, links.symbol, {}, links);
    links.dependencies = {tree.hardfloat / "common.scala",
                          tree.hardfloat / "rawFloatFromRecFN.scala"};
    links.symbol = "DivSqrtRecF64ToRaw_mulAddZ31";
    buildLinked(p, raw, links.symbol, {}, links);
    links.modules["DivSqrtRecF64ToRaw_mulAddZ31"] = {
        "DivSqrtRecF64ToRaw_mulAddZ31", {}};
    links.modules["RoundRawFNToRecFN"] = {"RoundRawFNToRecFN_e11_s53_Variant2",
                                          {11, 53, 1}};
    links.symbol = "DivSqrtRecF64_mulAddZ31";
    buildLinked(p, raw, links.symbol, {{"options", 0}}, links);
    links.modules["Mul54"] = {"Mul54", {}};
    links.modules["DivSqrtRecF64_mulAddZ31"] = {"DivSqrtRecF64_mulAddZ31", {0}};
    links.symbol = "DivSqrtRecF64";
    buildLinked(p, div, links.symbol, {}, links);
  }
  for (auto f : fs) {
    int latency = fmaLatency(core, f);
    pipelineTypes(p, src, f, std::min(latency - 1, 2));
    compile(p, src, "MulAddRecFNToRaw_preMul", {f.exp, f.sig});
    compile(p, src, "MulAddRecFNToRaw_postMul", {f.exp, f.sig});
    fmaPipe(p, src, pipes, f, latency, core.at("fpu").at("minFLen").asInt());
  }
  for (auto f : fs) {
    vector<int> args{f.exp, f.sig, 0};
    vector<int> round{f.exp, f.sig + 2, f.exp, f.sig, 0};
    compile(p, src, "RoundAnyRawFNToRecFN", round);
    sourceModule(p, src, "RoundRawFNToRecFN", args,
                 {{"RoundAnyRawFNToRecFN", round}});
    mulPipe(p, src, f, std::min(fmaLatency(core, f) - 1, 2));
    if (!smallDiv)
      continue; // BOOM v3 instantiates the separate double-precision divider.
    compile(p, src, "DivSqrtRawFN_small", args);
    sourceModule(p, src, "DivSqrtRecFNToRaw_small", args,
                 {{"DivSqrtRawFN_small", args}});
    sourceModule(
        p, src, "DivSqrtRecFN_small", args,
        {{"DivSqrtRecFNToRaw_small", args}, {"RoundRawFNToRecFN", args}});
  }
  for (auto f : fs)
    compile(p, src, "INToRecFN", {64, f.exp, f.sig});
  for (int width : {32, 64})
    compile(p, src, "RecFNToIN", {fs.back().exp, fs.back().sig, width});
  for (size_t i = 0; i + 1 < fs.size(); ++i) {
    vector<int> widths{fs.back().exp, fs.back().sig, fs[i].exp, fs[i].sig};
    auto round = widths;
    round.push_back(1);
    compile(p, src, "RoundAnyRawFNToRecFN", round);
    sourceModule(p, src, "RecFNToRecFN", widths,
                 {{"RoundAnyRawFNToRecFN", round}},
                 i ? "RecFNToRecFN_Variant" + to_string(i + 1) : "");
  }
  intToFP(p, src, fpConvert, fs,
          !shuttle.empty() ? fmaLatency(core, fs.back())
          : rocket         ? core.at("fpu").at("ifpuLatency").asInt()
                           : core.at("intToFpLatency").asInt());
  fpToFP(p, fpConvert, fs,
         rocket ? core.at("fpu").at("fpmuLatency").asInt()
                : fmaLatency(core, fs.back()));
  sourceModule(p, src, "CompareRecFN", {fs.back().exp, fs.back().sig});
}
} // namespace native::upstream
