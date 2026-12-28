// A source elaborator for a restricted Scala/Chisel grammar. Scala Int
// expressions and for loops run here. Hardware expressions produce the same
// module records as DirectEvents.scala, including source-ordered connects.
#include "scala.h"
#include "library_ir.h"

#include <algorithm>
#include <bit>
#include <cctype>
#include <charconv>
#include <cstdint>
#include <limits>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

namespace native {
namespace {
using std::string;
using View = std::string_view;

struct Token {
  View text;
  unsigned line;
};

[[noreturn]] void error(unsigned line, const string &what) {
  throw std::runtime_error("Chisel line " + std::to_string(line) + ": " + what);
}

bool letter(char c) {
  return c == '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z');
}

bool digit(char c) { return c >= '0' && c <= '9'; }

// Lex the entire compilation unit so comments and strings elsewhere in the
// file cannot be mistaken for the target class or for nested block boundaries.
std::vector<Token> lex(View source) {
  std::vector<Token> tokens;
  unsigned line = 1;
  size_t p = 0;
  auto at = [&](View s) { return source.substr(p).starts_with(s); };
  auto advance = [&] { line += source[p++] == '\n'; };
  while (p < source.size()) {
    char c = source[p];
    if (c == ' ' || c == '\t' || c == '\n' || c == '\r') {
      advance();
      continue;
    }
    if (at("//")) {
      while (p < source.size() && source[p] != '\n')
        ++p;
      continue;
    }
    if (at("/*")) {
      int depth = 1;
      p += 2;
      while (depth) {
        if (p == source.size())
          error(line, "unterminated block comment");
        if (at("/*")) {
          ++depth;
          p += 2;
        } else if (at("*/")) {
          --depth;
          p += 2;
        } else
          advance();
      }
      continue;
    }
    auto start = p;
    auto startLine = line;
    if (c == '"' || c == '\'') {
      View quote = source.substr(p, at("\"\"\"") ? 3 : 1);
      p += quote.size();
      while (!at(quote)) {
        if (p == source.size())
          error(line, "unterminated literal");
        if (quote.size() == 1 && at("\\") && p + 1 < source.size())
          ++p;
        advance();
      }
      p += quote.size();
      // A Scala multiline literal can end with additional literal quotes
      // immediately before the delimiter (as in Rocket's address mappings).
      if (quote.size() == 3)
        while (p < source.size() && source[p] == '"')
          ++p;
    } else if (letter(c)) {
      while (p < source.size() && (letter(source[p]) || digit(source[p])))
        ++p;
    } else if (digit(c)) {
      if (at("0x")) {
        p += 2;
        while (p < source.size() &&
               std::isxdigit(static_cast<unsigned char>(source[p])))
          ++p;
      } else
        while (p < source.size() && digit(source[p]))
          ++p;
    } else if (at("===") || at("=/=")) {
      p += 3;
    } else if (at(":=") || at("<-") || at(">=") || at("<=") || at("&&") ||
               at("||") || at("=>") || at("==") || at("<<") || at("+:") ||
               at("++") || at("##") || at(">>") || at("->")) {
      p += 2;
    } else {
      ++p;
    }
    tokens.push_back({source.substr(start, p - start), startLine});
  }
  tokens.push_back({{}, line});
  return tokens;
}

// FCB1 uses signed big-endian 32-bit integers and length-prefixed strings.
string tag(int n) { return string(1, static_cast<char>(n)); }

string word(int32_t n) {
  uint32_t u = static_cast<uint32_t>(n);
  return tag(u >> 24) + tag((u >> 16) & 255) + tag((u >> 8) & 255) +
         tag(u & 255);
}

string text(View s) { return word(s.size()) + string(s); }
string reference(View id) { return tag(1) + text(id); }

struct Type {
  int width;
  bool boolean = false;
  int lanes = 0; // zero denotes a scalar

  string encode() const {
    return (lanes ? tag(7) + word(lanes) : string()) + tag(1) + word(width);
  }
};

struct Value {
  Type type;
  string bytes;
  int constant = 0;
  bool writable = false;
  // Sequence elements and tuples are elaboration-time values. Never encode
  // these as hardware unless a Chisel combinator consumes them.
  std::vector<Value> elements{};
  bool sequence = false;
  bool option = false;
  bool isInt() const { return !sequence && bytes.empty(); }
  static Value list(std::vector<Value> xs) {
    Value v{{0}, {}};
    v.sequence = true;
    v.elements = std::move(xs);
    return v;
  }
};

struct Statements {
  int count = 0;
  string bytes;
  void append(const string &s) {
    ++count;
    bytes += s;
  }
};

class Parser {
  const std::vector<Token> tokens;
  size_t pos = 0;
  std::map<string, int> ints;
  std::map<string, Value> values;
  std::set<string> names{"clock", "reset", "io"};
  std::map<string, int> nextSuffix;
  Statements body;
  string prefix;
  struct Function {
    std::vector<std::pair<string, string>> params;
    string result;
    size_t start;
  };
  std::map<string, Function> functions;
  std::map<string, size_t> constants;
  std::vector<Value> placeholders;
  size_t nextPlaceholder = 0;
  size_t depth = 0, calls = 0;
  size_t finalNodeOffset = 0;
  string finalNodeName, finalNodeBase;
  // For generators with explicit value bindings, Chisel assigns the outer
  // binding's name to the final primitive rather than an intermediate _T.
  void nameResult(Value &v, const string &name, size_t start) {
    if (v.option && !v.elements.empty())
      return nameResult(v.elements.front(), name, start);
    if (v.isInt() || v.sequence || finalNodeOffset < start ||
        v.bytes != reference(finalNodeName))
      return;
    // A visible val replaces this transient node. Reuse the suffix in
    // subsequent expansions of the same local function.
    --nextSuffix.at(finalNodeBase);
    names.erase(finalNodeName);
    auto bound = fresh(name);
    body.bytes.replace(finalNodeOffset, text(finalNodeName).size(),
                       text(bound));
    v.bytes = reference(bound);
    finalNodeName.clear();
  }

  View peek() const { return tokens[pos].text; }
  [[noreturn]] void fail(const string &what) const {
    error(tokens[pos].line, what + " near '" + string(peek()) + "'");
  }
  bool take(View s) {
    if (peek() != s)
      return false;
    ++pos;
    return true;
  }
  void expect(View s) {
    if (!take(s))
      fail("expected '" + string(s) + "'");
  }
  string identifier() {
    if (peek().empty() || !letter(peek().front()))
      fail("expected identifier");
    return string(tokens[pos++].text);
  }
  string fresh(const string &base) {
    auto &counter = nextSuffix[base];
    while (true) {
      string name = counter ? base + "_" + std::to_string(counter) : base;
      ++counter;
      if (names.insert(name).second)
        return name;
    }
  }

  // Evaluate only host expressions in size, index and range positions.
  int integer(const Value &v) {
    if (!v.isInt())
      fail("expected a Scala Int");
    return v.constant;
  }
  Value host(int64_t n) {
    if (n < std::numeric_limits<int32_t>::min() ||
        n > std::numeric_limits<int32_t>::max())
      fail("integer overflow");
    return {{0}, {}, static_cast<int>(n)};
  }
  void scalar(const Value &v) {
    if (v.isInt() || v.sequence || v.type.lanes)
      fail("expected a scalar signal");
  }
  void boolean(const Value &v) {
    scalar(v);
    if (!v.type.boolean)
      fail("expected a Bool");
  }
  Type type() {
    if (take("Bool")) {
      expect("(");
      expect(")");
      return {1, true};
    }
    if (take("UInt")) {
      expect("(");
      // .W is a suffix. Arithmetic must be grouped, as in (2*n).W.
      int width = integer(atom());
      expect(".");
      expect("W");
      expect(")");
      if (width <= 0 || width > 65536)
        fail("unsupported UInt width");
      return {width};
    }
    expect("Vec");
    expect("(");
    int n = integer(expression());
    expect(",");
    Type t = type();
    expect(")");
    if (t.lanes || n < 1 || n > 4096)
      fail("unsupported vector dimensions");
    t.lanes = n;
    return t;
  }

  Value node(Type type, const string &rhs, const string &hint = {}) {
    finalNodeBase =
        hint.empty() ? (prefix.empty() ? "_T" : "_" + prefix + "_T") : hint;
    auto id = fresh(finalNodeBase);
    finalNodeOffset = body.bytes.size() + 1;
    finalNodeName = id;
    body.append(tag(5) + text(id) + rhs);
    return {type, reference(id)};
  }
  Value prim(View op, Type result, const Value &a, const Value &b,
             const string &hint = {}) {
    return node(result,
                tag(8) + text(op) + word(2) + a.bytes + b.bytes + word(0),
                hint);
  }
  Value literal(int n, bool isBool, int width = 0) {
    if (n < 0)
      fail("negative UInt literal");
    int bits = std::max(1, int(std::bit_width(unsigned(n))));
    if (width) {
      if (width < bits || width > 65536)
        fail("invalid literal width");
      bits = width;
    }
    return {{bits, isBool}, tag(5) + word(bits) + text(std::to_string(n)), n};
  }
  Value subscript(const Value &base, const Value &idx) {
    if (base.isInt())
      fail("cannot index a Scala Int");
    if (!base.type.lanes) {
      int i = integer(idx);
      if (i < 0 || i >= base.type.width)
        fail("bit index out of bounds");
      return node({1, true}, tag(8) + text("bits") + word(1) + base.bytes +
                                 word(2) + word(i) + word(i));
    }
    string bytes;
    if (idx.isInt()) {
      int i = idx.constant;
      if (i < 0 || i >= base.type.lanes)
        fail("vector index out of bounds");
      bytes = tag(3) + base.bytes + word(i);
    } else {
      scalar(idx);
      bytes = tag(4) + base.bytes + idx.bytes;
    }
    return {{base.type.width, base.type.boolean}, bytes, 0, base.writable};
  }

  // Vec.asUInt packs lane zero in the low bits. Chisel's pairwise Cat tree
  // splits odd-length ranges into a short low half and a longer high half.
  Value pack(const Value &vec, int first, int count, const string &path) {
    if (count == 1)
      return subscript(vec, host(first));
    int half = count / 2;
    auto lo = pack(vec, first, half, path + "_lo");
    auto hi = pack(vec, first + half, count - half, path + "_hi");
    return prim("cat", {vec.type.width * count}, hi, lo,
                path.empty() ? string() : prefix + path);
  }

  Value mux(const Value &sel, const Value &a, const Value &b) {
    boolean(sel);
    scalar(a);
    scalar(b);
    return node({std::max(a.type.width, b.type.width),
                 a.type.boolean && b.type.boolean},
                tag(7) + sel.bytes + a.bytes + b.bytes);
  }

  Value concat(const std::vector<Value> &xs, size_t first, size_t n,
               const string &path) {
    if (n == 1)
      return xs[first];
    auto lo = concat(xs, first, n / 2, path + "_lo");
    auto hi = concat(xs, first + n / 2, n - n / 2, path + "_hi");
    return prim("cat", {lo.type.width + hi.type.width}, hi, lo,
                path.empty() ? string() : prefix + path);
  }

  Value fillInterleaved() {
    expect("(");
    int n = integer(expression());
    expect(",");
    auto x = expression();
    expect(")");
    scalar(x);
    if (n <= 0 || n > 30 || x.type.width < 1 || x.type.width > 4096)
      fail("unsupported FillInterleaved dimensions");
    std::vector<Value> bits;
    for (int i = 0; i < x.type.width; ++i)
      bits.push_back(subscript(x, host(i)));
    auto ones = literal((1 << n) - 1, false, n), zeros = literal(0, false, n);
    for (auto &v : bits)
      v = mux(v, ones, zeros);
    return concat(bits, 0, bits.size(), "");
  }

  // Skip an unevaluated block while retaining source tokens. This is used
  // for both lazy Scala function bodies and unselected compile-time branches.
  size_t balanced(View open, View close) {
    expect(open);
    size_t level = 1;
    while (level) {
      if (peek().empty())
        fail("unclosed " + string(open));
      if (take(open))
        ++level;
      else if (take(close))
        --level;
      else
        ++pos;
    }
    return pos;
  }

  void checkType(const string &type, const Value &arg) {
    if (type == "Int")
      integer(arg);
    else if (type == "Bool")
      boolean(arg);
    else if (type == "UInt")
      scalar(arg);
    else
      fail("unsupported function type " + type);
  }

  void define() {
    auto name = identifier();
    Function f;
    expect("(");
    std::set<string> seen;
    if (!take(")")) {
      do {
        auto id = identifier();
        if (!seen.insert(id).second)
          fail("duplicate function parameter " + id);
        expect(":");
        f.params.emplace_back(id, identifier());
      } while (take(","));
      expect(")");
    }
    expect(":");
    f.result = identifier();
    expect("=");
    f.start = pos;
    balanced("{", "}");
    if (!functions.emplace(name, std::move(f)).second)
      fail("duplicate function " + name);
  }

  Value invoke(const Function &fn) {
    expect("(");
    std::map<string, Value> args;
    for (const auto &[id, t] : fn.params) {
      if (!args.empty())
        expect(",");
      auto arg = expression();
      checkType(t, arg);
      args.emplace(id, std::move(arg));
    }
    expect(")");
    if (++depth > 64 || ++calls > 65536)
      fail("generator recursion or expansion limit");
    auto savedPos = pos;
    auto savedValues = values;
    for (const auto &[key, arg] : args) {
      if (ints.contains(key))
        fail("shadowed constructor parameter " + key);
      values[key] = arg;
    }
    pos = fn.start;
    auto result = fn.result.empty() ? expression() : valueBlock();
    if (fn.result.empty())
      separator();
    else
      checkType(fn.result, result);
    values = std::move(savedValues);
    pos = savedPos;
    --depth;
    return result;
  }

  Value valueBlock() {
    expect("{");
    auto savedValues = values;
    auto savedFunctions = functions;
    while (peek() == "val" || peek() == "def" || peek() == "require") {
      if (take("require"))
        requirement();
      else if (take("val"))
        bind(identifier());
      else {
        expect("def");
        define();
      }
      separator();
    }
    auto result = expression();
    expect("}");
    values = std::move(savedValues);
    functions = std::move(savedFunctions);
    return result;
  }

  Value conditional() {
    expect("(");
    auto yes = integer(expression());
    expect(")");
    // Single expressions on either side of else. The selected arm alone
    // runs. Recursion stops at its Scala base case before hardware lowering.
    if (yes) {
      auto result = expression();
      expect("else");
      if (peek() == "{") {
        balanced("{", "}");
        return result;
      }
      while (peek() != "}" && peek() != ")" && peek() != ",") {
        if (peek().empty() || peek() == ";" || peek() == "else")
          fail("unsupported conditional");
        if (peek() == "(")
          balanced("(", ")");
        else if (peek() == "{")
          balanced("{", "}");
        else
          ++pos;
      }
      return result;
    }
    while (!take("else")) {
      if (peek().empty() || peek() == "}" || peek() == "if")
        fail("missing else");
      if (peek() == "(")
        balanced("(", ")");
      else if (peek() == "{")
        balanced("{", "}");
      else
        ++pos;
    }
    return expression();
  }

  // Interpret a Scala collection callback against each concrete generator
  // value. Arguments may be named or supplied by placeholder syntax (_).
  Value collection(Value seq, bool reduce) {
    if (!seq.sequence)
      fail("expected Scala collection");
    size_t start = pos + 1;
    size_t end = balanced("(", ")");
    auto resume = pos;
    auto savedPlaceholders = std::move(placeholders);
    auto savedNext = nextPlaceholder;
    auto eval = [&](std::vector<Value> args) {
      if (++calls > 65536)
        fail("generator expansion limit");
      pos = start;
      auto savedValues = values;
      placeholders.clear();
      nextPlaceholder = 0;
      if (tokens[pos + 1].text == "=>") {
        auto id = identifier();
        expect("=>");
        if (args.size() != 1 || ints.contains(id))
          fail("invalid lambda parameters");
        values[id] = args[0];
      } else
        placeholders = std::move(args);
      auto result = expression();
      if (pos + 1 != end || nextPlaceholder != placeholders.size())
        fail("invalid generator callback");
      values = std::move(savedValues);
      return result;
    };
    Value result{{0}, {}};
    if (reduce) {
      if (seq.elements.empty())
        fail("empty reduction");
      result = seq.elements.front();
      for (size_t i = 1; i < seq.elements.size(); ++i)
        result = eval({result, seq.elements[i]});
    } else {
      for (auto &x : seq.elements)
        x = eval({x});
      result = std::move(seq);
    }
    placeholders = std::move(savedPlaceholders);
    nextPlaceholder = savedNext;
    pos = resume;
    return result;
  }

  Value lookup(string name) {
    if (name == "io") {
      expect(".");
      name += "." + identifier();
    }
    auto it = values.find(name);
    if (it == values.end())
      fail("unknown signal " + name);
    return it->second;
  }

  // Chisel combinators expand at elaboration time. Keep the original order
  // of operand evaluation and the balanced tree used for packing and counts.
  using Wide = unsigned __int128;
  Value wideLiteral(Wide n, int width) {
    if (width <= 0 || width > 128)
      fail("unsupported wide literal");
    string digits;
    do {
      digits.push_back('0' + n % 10);
      n /= 10;
    } while (n);
    std::reverse(digits.begin(), digits.end());
    return {{width}, tag(5) + word(width) + text(digits)};
  }
  Value unary(View op, Type t, const Value &v) {
    scalar(v);
    return node(t, tag(8) + text(op) + word(1) + v.bytes + word(0));
  }
  Value slice(const Value &v, int hi, int lo) {
    scalar(v);
    if (lo < 0 || hi < lo || hi >= v.type.width)
      fail("bit slice out of bounds");
    return node({hi - lo + 1}, tag(8) + text("bits") + word(1) + v.bytes +
                                   word(2) + word(hi) + word(lo));
  }
  Value reverseBits(Value v) {
    scalar(v);
    int width = v.type.width;
    if (width < 8 || width > 64 || !std::has_single_bit(unsigned(width)))
      fail("Reverse expects a power-of-two width in [8,64]");
    auto mask = wideLiteral((Wide(1) << width) - 1, width);
    for (int shift = width / 2; shift; shift /= 2) {
      auto low = shift == width / 2 ? wideLiteral((Wide(1) << shift) - 1, shift)
                                    : slice(mask, width - shift - 1, 0);
      auto high = binary("<<", low, host(shift));
      mask = binary("^", mask, high);
      auto shifted = node({width - shift}, tag(8) + text("shr") + word(1) +
                                               v.bytes + word(1) + word(shift));
      auto right = binary("&", shifted, mask);
      auto left = binary("<<", slice(v, width - shift - 1, 0), host(shift));
      auto inv = unary("not", {width}, mask);
      v = binary("|", right, binary("&", left, inv));
    }
    return v;
  }
  Value pop(const std::vector<Value> &xs, size_t start, unsigned size) {
    if (size == 1)
      return xs.at(start);
    auto l = pop(xs, start, size / 2);
    auto r = pop(xs, start + size / 2, size - size / 2);
    auto sum = prim("add", {std::max(l.type.width, r.type.width) + 1}, l, r);
    return slice(sum, std::bit_width(size) - 1, 0);
  }
  Value intrinsic(const string &id) {
    expect("(");
    auto x = expression();
    if (id == "Fill") {
      int n = integer(x);
      expect(",");
      auto bit = expression();
      expect(")");
      boolean(bit);
      if (n < 1 || n > 127)
        fail("unsupported Fill length");
      return mux(bit, wideLiteral((Wide(1) << n) - 1, n), wideLiteral(0, n));
    }
    expect(")");
    if (id == "VecInit") {
      if (!x.sequence || x.elements.empty() || x.elements.size() > 4096)
        fail("invalid VecInit length");
      Type t = x.elements.front().type;
      t.lanes = x.elements.size();
      auto id = fresh("_" + prefix + "_WIRE");
      body.append(tag(1) + text(id) + t.encode());
      Value vec{t, reference(id)};
      for (int i = 0; i < t.lanes; i++) {
        scalar(x.elements[i]);
        if (x.elements[i].type.width != t.width)
          fail("heterogeneous VecInit");
        body.append(tag(6) + subscript(vec, host(i)).bytes +
                    x.elements[i].bytes);
      }
      return vec;
    }
    if (id == "Reverse")
      return reverseBits(x);
    scalar(x);
    int width = x.type.width;
    if (width < 1 || width > 128)
      fail("unsupported bit reduction width");
    std::vector<Value> xs;
    for (int i = 0; i < width; i++)
      xs.push_back(subscript(x, host(i)));
    if (id == "PopCount")
      return pop(xs, 0, width);
    auto v = wideLiteral(0, width);
    for (int i = width; i--;)
      v = mux(xs[i], wideLiteral(Wide(1) << i, width), v);
    return v;
  }
  Value asVec(Value x) {
    expect("(");
    auto t = type();
    expect(")");
    scalar(x);
    if (!t.lanes || t.width * t.lanes != x.type.width)
      fail("unsupported asTypeOf shape");
    auto id = fresh(prefix.empty() ? "WIRE" : prefix);
    auto normalized = fresh("_" + id + "_WIRE");
    body.append(tag(1) + text(id) + t.encode());
    body.append(tag(1) + text(normalized) + x.type.encode());
    body.append(tag(6) + reference(normalized) + x.bytes);
    Value v{t, reference(id)};
    for (int i = 0; i < t.lanes; i++) {
      auto bits = slice({x.type, reference(normalized)}, (i + 1) * t.width - 1,
                        i * t.width);
      body.append(tag(6) + subscript(v, host(i)).bytes + bits.bytes);
    }
    return v;
  }
  Value muxLookup() {
    expect("(");
    auto key = expression();
    scalar(key);
    expect(",");
    auto result = expression();
    expect(")");
    expect("(");
    auto pairs = expression();
    expect(")");
    if (!pairs.sequence)
      fail("expected MuxLookup mapping");
    std::set<int> keys;
    bool literals = true;
    for (auto &pair : pairs.elements) {
      if (!pair.sequence || pair.elements.size() != 2)
        fail("expected a MuxLookup pair");
      const auto &k = pair.elements[0];
      scalar(k);
      if (k.bytes[0] != 5 || k.type.width > key.type.width)
        literals = false;
      else
        keys.insert(k.constant);
    }
    // Chisel uses the first entry as its default on a total mapping.
    bool total = literals && key.type.width >= 0 && key.type.width < 31 &&
                 keys.size() == (1u << key.type.width);
    for (auto &pair : pairs.elements) {
      if (total)
        result = pair.elements[1];
      else
        result =
            mux(binary("===", pair.elements[0], key), pair.elements[1], result);
      total = false;
    }
    return result;
  }
  Value matches(Value opt) {
    if (!opt.option || opt.elements.size() > 1)
      fail("expected Option");
    expect("{");
    expect("case");
    expect("Some");
    expect("(");
    auto name = identifier();
    expect(")");
    expect("=>");
    Value result{{0}, {}};
    if (!opt.elements.empty()) {
      if (!values.emplace(name, opt.elements.front()).second)
        fail("shadowed match variable");
      result = expression();
      values.erase(name);
    } else
      skipArm("case");
    expect("case");
    expect("_");
    expect("=>");
    if (opt.elements.empty())
      result = expression();
    else
      skipArm("}");
    expect("}");
    return result;
  }
  void skipArm(View until) {
    while (peek() != until) {
      if (peek().empty() || peek() == "}" || peek() == ";" || peek() == ")" ||
          peek() == ",")
        fail("unsupported conditional");
      if (peek() == "(")
        balanced("(", ")");
      else if (peek() == "{")
        balanced("{", "}");
      else
        ++pos;
    }
  }
  void requirement() {
    expect("(");
    bool condition = integer(expression());
    expect(")");
    if (!condition)
      fail("generator requirement failed");
  }

  Value atom() {
    if (take("(")) {
      auto v = expression();
      if (take(","))
        v = Value::list({v, expression()});
      expect(")");
      return v;
    }
    if (peek() == "{")
      return valueBlock();
    if (take("if"))
      return conditional();
    if (take("_")) {
      if (nextPlaceholder >= placeholders.size())
        fail("unbound placeholder");
      return placeholders[nextPlaceholder++];
    }
    if (peek().starts_with("\"b") && peek().ends_with("\"")) {
      auto raw = tokens[pos++].text;
      auto digits = raw.substr(2, raw.size() - 3);
      int n = 0;
      auto res =
          std::from_chars(digits.data(), digits.data() + digits.size(), n, 2);
      if (res.ec != std::errc() || res.ptr != digits.data() + digits.size())
        fail("invalid binary literal");
      return host(n);
    }
    if (peek() == "~" || peek() == "!") {
      bool logical = take("!");
      if (!logical)
        expect("~");
      auto arg = expression(11);
      scalar(arg);
      if (logical) {
        boolean(arg);
        return prim("eq", {1, true}, arg, literal(0, true));
      }
      return node(arg.type,
                  tag(8) + text("not") + word(1) + arg.bytes + word(0));
    }
    if (peek().empty())
      fail("unexpected end of expression");
    if (digit(peek().front())) {
      auto s = tokens[pos++].text;
      int n = 0;
      int base = s.starts_with("0x") ? 16 : 10;
      if (base == 16)
        s.remove_prefix(2);
      if (std::from_chars(s.data(), s.data() + s.size(), n, base).ec !=
          std::errc())
        fail("invalid integer");
      return host(n);
    }
    auto id = identifier();
    if (id == "coreParams") {
      expect(".");
      id = identifier();
    }
    if (auto it = ints.find(id); it != ints.end())
      return host(it->second);
    if (id == "true" || id == "false") {
      expect(".");
      expect("B");
      return literal(id == "true", true);
    }
    if (auto fn = functions.find(id); fn != functions.end()) {
      auto def = fn->second;
      return invoke(def);
    }
    if (id == "Fill" || id == "Reverse" || id == "PopCount" ||
        id == "PriorityEncoderOH" || id == "VecInit")
      return intrinsic(id);
    if (id == "MuxLookup")
      return muxLookup();
    if (id == "Option") {
      expect(".");
      expect("when");
      expect("(");
      auto cond = integer(expression());
      expect(")");
      if (!cond) {
        balanced("(", ")");
        auto none = Value::list({});
        none.option = true;
        return none;
      }
      expect("(");
      auto result = Value::list({expression()});
      result.option = true;
      expect(")");
      return result;
    }
    if (id == "Nil")
      return Value::list({});
    if (id == "Seq") {
      expect("(");
      std::vector<Value> items;
      while (!take(")")) {
        items.push_back(expression());
        if (!take(",")) {
          expect(")");
          break;
        }
      }
      return Value::list(std::move(items));
    }
    if (id == "FillInterleaved")
      return fillInterleaved();
    if (id == "PriorityMux") {
      expect("(");
      auto pairs = expression();
      expect(")");
      if (!pairs.sequence || pairs.elements.empty())
        fail("empty PriorityMux");
      Value result{{0}, {}};
      for (auto it = pairs.elements.rbegin(); it != pairs.elements.rend();
           ++it) {
        if (!it->sequence || it->elements.size() != 2)
          fail("expected selector and value pair");
        boolean(it->elements[0]);
        scalar(it->elements[1]);
        result = it == pairs.elements.rbegin()
                     ? it->elements[1]
                     : mux(it->elements[0], it->elements[1], result);
      }
      return result;
    }
    if (id == "log2Ceil") {
      expect("(");
      int n = integer(expression());
      expect(")");
      if (n <= 0)
        fail("invalid log2Ceil argument");
      return host(std::bit_width(unsigned(n - 1)));
    }
    if (id == "RegNext") {
      expect("(");
      Value input = expression();
      expect(")");
      scalar(input);
      auto name = fresh(prefix.empty() ? "REG" : prefix + "_REG");
      // Chisel leaves the width of an element RegNext to CIRCT inference.
      auto type = input.type;
      if (!type.boolean)
        type.width = -1;
      body.append(tag(2) + text(name) + type.encode() + reference("clock"));
      body.append(tag(6) + reference(name) + input.bytes);
      return {input.type, reference(name)};
    }
    if (id == "Mux" || id == "Cat") {
      expect("(");
      auto a = expression();
      expect(",");
      auto b = expression();
      scalar(a);
      scalar(b);
      if (id == "Cat") {
        expect(")");
        return prim("cat", {a.type.width + b.type.width}, a, b);
      }
      expect(",");
      auto c = expression();
      expect(")");
      return mux(a, b, c);
    }
    if (auto it = constants.find(id);
        it != constants.end() && !values.contains(id)) {
      if (++depth > 64)
        fail("recursive constant");
      auto saved = pos;
      pos = it->second;
      auto v = expression();
      separator();
      pos = saved;
      --depth;
      return v;
    }
    return lookup(id);
  }

  static int precedence(View op) {
    if (op == "to" || op == "until")
      return 1;
    if (op == "|" || op == "||")
      return 2;
    if (op == "^")
      return 3;
    if (op == "&" || op == "&&")
      return 4;
    if (op == "===" || op == "=/=" || op == "==")
      return 5;
    if (op == "<" || op == ">" || op == "<=" || op == ">=" || op == "<<" ||
        op == ">>")
      return 6;
    if (op == "+:")
      return 7;
    if (op == "+" || op == "-" || op == "++" || op == "->")
      return 8;
    if (op == "##")
      return 10;
    if (op == "*" || op == "/" || op == "%")
      return 9;
    return 0;
  }

  Value binary(View op, const Value &a, const Value &b) {
    if (op == "to" || op == "until") {
      int64_t first = integer(a), end = int64_t(integer(b)) + (op == "to");
      if (end - first > 8192)
        fail("unsupported generator range");
      std::vector<Value> seq;
      for (auto i = first; i < end; ++i)
        seq.push_back(host(i));
      return Value::list(std::move(seq));
    }
    if (op == "+:") {
      if (!b.sequence)
        fail("expected Scala collection");
      auto seq = b.elements;
      seq.insert(seq.begin(), a);
      return Value::list(std::move(seq));
    }
    if (op == "->")
      return Value::list({a, b});
    if (op == "++") {
      if (!a.sequence || !b.sequence ||
          a.elements.size() + b.elements.size() > 8192)
        fail("invalid sequence concatenation");
      auto result = a;
      result.elements.insert(result.elements.end(), b.elements.begin(),
                             b.elements.end());
      return result;
    }
    if (op == "##") {
      scalar(a);
      scalar(b);
      return prim("cat", {a.type.width + b.type.width}, a, b);
    }
    if (op == ">>") {
      scalar(a);
      scalar(b);
      return prim("dshr", a.type, a, b);
    }
    if (op == "<<") {
      int shift = integer(b);
      if (shift < 0 || shift > 65536)
        fail("invalid shift amount");
      if (a.isInt()) {
        if (shift > 30)
          fail("unsupported integer shift");
        return host(int64_t(integer(a)) * (int64_t(1) << shift));
      }
      scalar(a);
      return node({a.type.width + shift}, tag(8) + text("shl") + word(1) +
                                              a.bytes + word(1) + word(shift));
    }
    if (a.isInt() || b.isInt()) {
      int64_t x = integer(a), y = integer(b);
      if (op == "==")
        return host(x == y);
      if (op == ">")
        return host(x > y);
      if (op == "<")
        return host(x < y);
      if (op == ">=")
        return host(x >= y);
      if (op == "<=")
        return host(x <= y);
      if (op == "+")
        return host(x + y);
      if (op == "-")
        return host(x - y);
      if (op == "*")
        return host(x * y);
      if ((op == "/" || op == "%") && y == 0)
        fail("division by zero");
      if (op == "/")
        return host(x / y);
      if (op == "%")
        return host(x % y);
      fail("unsupported Scala Int operator");
    }
    scalar(a);
    scalar(b);
    if (op == "^")
      return prim("xor",
                  {std::max(a.type.width, b.type.width),
                   a.type.boolean && b.type.boolean},
                  a, b);
    if (op == "+" || op == "-") {
      auto width = std::max(a.type.width, b.type.width);
      auto sum = prim(op == "+" ? "add" : "sub", {width + 1}, a, b);
      return node({width}, tag(8) + text("tail") + word(1) + sum.bytes +
                               word(1) + word(1));
    }
    if (op == "&&" || op == "||") {
      boolean(a);
      boolean(b);
    }
    if (op == "&" || op == "&&" || op == "|" || op == "||")
      return prim(op.front() == '&' ? "and" : "or",
                  {std::max(a.type.width, b.type.width),
                   a.type.boolean && b.type.boolean},
                  a, b);
    for (auto [token, name] : {std::pair{"===", "eq"},
                               {"=/=", "neq"},
                               {">=", "geq"},
                               {"<=", "leq"},
                               {">", "gt"},
                               {"<", "lt"}})
      if (op == token)
        return prim(name, {1, true}, a, b);
    fail("unsupported hardware operator");
  }

  Value expression(int minPrecedence = 1) {
    auto v = atom();
    while (true) {
      if (peek() == "." && tokens[pos + 1].text != "W") {
        expect(".");
        if (v.type.lanes && (peek() == "map" || peek() == "reverse")) {
          std::vector<Value> xs;
          for (int i = 0; i < v.type.lanes; i++)
            xs.push_back(subscript(v, host(i)));
          v = Value::list(std::move(xs));
        }
        if (take("B")) {
          int x = integer(v);
          if (x < 0 || x > 1)
            fail("expected boolean");
          v = literal(x, true);
        } else if (take("isOneOf")) {
          expect("(");
          std::vector<Value> eq;
          do {
            eq.push_back(binary("===", v, expression()));
          } while (take(","));
          expect(")");
          v = eq.at(0);
          for (size_t i = 1; i < eq.size(); ++i)
            v = binary("||", v, eq[i]);
        } else if (take("orR"))
          v = unary("orr", {1, true}, v);
        else if (take("asSInt"))
          v = unary("asSInt", v.type, v);
        else if (take("asTypeOf"))
          v = asVec(v);
        else if (take("U")) {
          int width = 0;
          if (take("(")) {
            width = integer(expression());
            expect(".");
            expect("W");
            expect(")");
            if (width <= 0)
              fail("invalid literal width");
          }
          v = literal(integer(v), false, width);
        } else if (v.sequence && take("init")) {
          if (v.elements.empty())
            fail("empty collection");
          v.elements.pop_back();
        } else if (v.sequence && take("reverse")) {
          std::reverse(v.elements.begin(), v.elements.end());
        } else if (v.sequence && (peek() == "map" || peek() == "reduce")) {
          bool reduce = tokens[pos++].text == "reduce";
          v = collection(std::move(v), reduce);
        } else if (take("asUInt") && v.type.lanes)
          v = pack(v, 0, v.type.lanes, "");
        else
          fail("unsupported signal conversion");
      } else if (tokens[pos].line == tokens[pos - 1].line && take("(")) {
        auto idx = expression();
        if (take(",")) {
          int hi = integer(idx), lo = integer(expression());
          scalar(v);
          if (lo < 0 || hi < lo || hi >= v.type.width)
            fail("bit slice out of bounds");
          v = node({hi - lo + 1}, tag(8) + text("bits") + word(1) + v.bytes +
                                      word(2) + word(hi) + word(lo));
        } else
          v = subscript(v, idx);
        expect(")");
      } else if (minPrecedence == 1 && take("match")) {
        v = matches(v);
      } else if (precedence(peek()) >= minPrecedence) {
        auto op = tokens[pos++].text;
        auto rhs = expression(precedence(op) + (op != "+:"));
        v = binary(op, v, rhs);
      } else
        return v;
    }
  }

  void separator() {
    if (take(";") || peek() == "}")
      return;
    if (tokens[pos].line == tokens[pos - 1].line)
      fail("expected newline or semicolon");
  }

  string ioBundle() {
    expect("val");
    expect("io");
    expect("=");
    expect("IO");
    expect("(");
    expect("new");
    expect("Bundle");
    expect("{");
    int count = 0;
    string fields;
    while (!take("}")) {
      expect("val");
      string id = identifier();
      expect("=");
      bool input = take("Input");
      if (!input)
        expect("Output");
      expect("(");
      auto t = type();
      expect(")");
      auto wire = tag(2) + reference("io") + text(id);
      if (!values.emplace("io." + id, Value{t, wire, 0, !input}).second)
        fail("duplicate bundle field " + id);
      fields += text(id) + tag(input) + t.encode();
      ++count;
      separator();
    }
    expect(")");
    if (!count)
      fail("empty IO bundle");
    return tag(6) + word(count) + fields;
  }

  void bind(string name) {
    if (ints.contains(name) || values.contains(name) || names.contains(name))
      fail("duplicate declaration " + name);
    expect("=");
    auto old = prefix;
    prefix = old.empty() ? name : old + "_" + name;
    size_t start = body.bytes.size();
    auto value = expression();
    nameResult(value, prefix, start);
    values.emplace(name, std::move(value));
    prefix = old;
  }

  void declare() {
    if (take("(")) {
      auto first = identifier();
      expect(",");
      auto second = identifier();
      expect(")");
      expect("=");
      auto start = body.bytes.size();
      auto pair = expression();
      if (!pair.sequence || pair.elements.size() != 2)
        fail("expected pair");
      int i = 0;
      for (const auto &name : {first, second}) {
        auto &v = pair.elements[i++];
        nameResult(v, name, start);
        if (!values.emplace(name, v).second)
          fail("duplicate tuple member");
      }
      return;
    }
    auto name = identifier();
    if (peek() == "=" && tokens[pos + 1].text != "Reg" &&
        tokens[pos + 1].text != "Wire") {
      bind(name);
      return;
    }
    if (ints.contains(name) || !names.insert(name).second)
      fail("duplicate declaration " + name);
    expect("=");
    bool reg = take("Reg");
    if (!reg)
      expect("Wire");
    expect("(");
    auto t = type();
    expect(")");
    body.append(tag(reg ? 2 : 1) + text(name) + t.encode() +
                (reg ? reference("clock") : string()));
    values.emplace(name, Value{t, reference(name), 0, true});
  }

  void connect() {
    auto name = identifier();
    prefix = name;
    if (name == "io" && peek() == ".")
      prefix += "_" + string(tokens[pos + 1].text);
    auto lhs = lookup(name);
    if (take("(")) {
      auto idx = expression();
      expect(")");
      lhs = subscript(lhs, idx);
    }
    if (!lhs.writable)
      fail("illegal assignment destination");
    expect(":=");
    auto rhs = expression();
    scalar(lhs);
    scalar(rhs);
    body.append(tag(6) + lhs.bytes + rhs.bytes);
  }

  void branch() {
    expect("(");
    auto pred = expression();
    boolean(pred);
    expect(")");
    auto parent = std::move(body);
    body = {};
    block(false);
    parent.append(tag(8) + pred.bytes + word(body.count) + body.bytes +
                  word(0));
    body = std::move(parent);
  }

  void unroll() {
    expect("(");
    auto var = identifier();
    expect("<-");
    auto first = integer(expression(2));
    expect("until");
    auto limit = integer(expression());
    expect(")");
    if (first < 0 || limit <= first || limit - first > 8192)
      fail("unsupported loop range");
    if (ints.contains(var) || names.contains(var))
      fail("shadowed loop variable");
    auto start = pos;
    for (int i = first; i < limit; ++i) {
      pos = start;
      ints[var] = i;
      block(false);
    }
    ints.erase(var);
  }

  void block(bool module) {
    expect("{");
    if (module && bundle.empty()) {
      while (peek() == "val" && tokens[pos + 1].text != "io") {
        expect("val");
        bind(identifier());
        separator();
      }
      bundle = ioBundle();
      separator();
    }
    while (!take("}")) {
      prefix.clear();
      if (module && take("val"))
        declare();
      else if (take("override")) {
        expect("def");
        expect("desiredName");
        expect("=");
        expect("\"" + outputName + "\"");
      } else if (take("if")) {
        expect("(");
        bool yes = integer(expression());
        expect(")");
        if (yes)
          block(false);
        else
          balanced("{", "}");
      } else if (take("require"))
        requirement();
      else if (take("when"))
        branch();
      else if (take("for"))
        unroll();
      else
        connect();
      separator();
    }
  }

  string bundle, outputName;

public:
  explicit Parser(View source) : tokens(lex(source)) {}

  string compile(View name, const std::map<string, int> &params) {
    if (name.empty())
      fail("empty class name");
    outputName = string(name);
    // The Rocket integer ALU overrides desiredName and inherits its IO.
    const bool alu = name == "RocketALU";
    View className = alu ? "ALU" : name;
    size_t baseClass = 0;
    for (size_t i = 0; i + 1 < tokens.size(); ++i) {
      if (tokens[i].text == "class" && tokens[i + 1].text == "AbstractALU")
        baseClass = i + 2;
      if (tokens[i].text != "class" || tokens[i + 1].text != className)
        continue;
      if (pos)
        fail("ambiguous class " + string(name));
      pos = i + 2;
    }
    if (!pos)
      fail("missing class " + string(name));

    // Index nullary values in the Rocket constants trait. Evaluate only
    // definitions referenced by the selected class, directly from source.
    for (size_t i = 0; i + 2 < tokens.size(); ++i) {
      bool companion =
          alu && tokens[i].text == "object" && tokens[i + 1].text == className;
      if (!companion && !(tokens[i].text == "trait" &&
                          tokens[i + 1].text == (alu ? "ScalarOpConstants"
                                                     : "MemoryOpConstants")))
        continue;
      auto save = pos;
      pos = i + 2;
      auto end = balanced("{", "}");
      pos = save;
      for (size_t j = i + 3; j + 3 < end; ++j) {
        auto kind = tokens[j].text;
        if (companion && kind == "def" && tokens[j + 2].text == "(") {
          auto cursor = pos;
          pos = j + 1;
          auto key = identifier();
          Function f;
          expect("(");
          do {
            auto id = identifier();
            expect(":");
            f.params.emplace_back(id, identifier());
          } while (take(","));
          expect(")");
          expect("=");
          f.start = pos;
          functions.emplace(key, std::move(f));
          pos = cursor;
        }
        if ((kind == "val" || kind == "def") && tokens[j + 2].text == "=") {
          auto key = string(tokens[j + 1].text);
          if (!constants.emplace(key, j + 3).second)
            fail("duplicate constant " + key);
        }
      }
    }
    // The host provides the elaboration context, never a port or signal graph.
    bool implicit = false;
    if (take("(")) {
      implicit = take("implicit");
      if (implicit) {
        expect("p");
        expect(":");
        expect("Parameters");
      } else if (peek() != ")") {
        do {
          auto id = identifier();
          expect(":");
          expect("Int");
          auto it = params.find(id);
          if (it == params.end())
            fail("missing parameter " + id);
          if (!ints.emplace(*it).second)
            fail("duplicate parameter " + id);
        } while (take(","));
      }
      expect(")");
    }
    if (!implicit && take("(")) {
      implicit = true;
      expect("implicit");
      expect("p");
      expect(":");
      expect("Parameters");
      expect(")");
    }
    expect("extends");
    if (implicit && alu) {
      expect("AbstractALU");
      expect("(");
      expect(")");
      expect("(");
      expect("p");
      expect(")");
      auto cursor = pos;
      if (!baseClass)
        fail("missing AbstractALU");
      pos = baseClass;
      for (auto token : {"(", "implicit", "p", ":", "Parameters", ")",
                         "extends", "CoreModule", "(", ")", "(", "p", ")", "{"})
        expect(token);
      ints = params;
      if (ints.size() != 4 || !ints.contains("useZbb") ||
          !ints.contains("useZbs") || !ints.contains("usingConditionalZero") ||
          !ints.contains("xLen"))
        fail("expected xLen, useZbb, useZbs, usingConditionalZero");
      if (ints.at("xLen") != 32 && ints.at("xLen") != 64)
        fail("expected xLen=32 or 64");
      for (auto flag : {"useZbb", "useZbs", "usingConditionalZero"})
        if (ints.at(flag) != 0 && ints.at(flag) != 1)
          fail("expected a boolean ALU feature flag");
      bundle = ioBundle();
      expect("}");
      pos = cursor;
    } else if (implicit && peek() == "BoomModule") {
      expect("BoomModule");
      expect("(");
      expect(")");
      expect("(");
      expect("p");
      expect(")");
      for (auto &[id, value] : params) {
        if (ints.contains(id))
          continue;
        if (id != "nRasEntries" && id != "vaddrBitsExtended" &&
            id != "stqAddrSz")
          fail("unsupported inherited parameter " + id);
        ints[id] = value;
      }
    } else {
      expect("Module");
      if (take("("))
        expect(")");
      if (params.size() != ints.size())
        fail("unexpected parameter");
    }
    block(true);
    return tag(1) + text(name) + word(3) + text("clock") + tag(0) + tag(3) +
           text("reset") + tag(0) + tag(4) + text("io") + tag(1) + bundle +
           text(body.bytes);
  }
};
} // namespace

string library_ir::compileSyntax(string_view text) {
  auto tokens = lex(text);
  tokens.pop_back();
  // Count the children of each group so the runtime can reconstruct a syntax
  // tree without searching for matching delimiters or realigning line spans.
  std::vector<unsigned> counts(tokens.size() + 1);
  std::vector<size_t> parents{tokens.size()};
  for (size_t i = 0; i < tokens.size(); ++i) {
    auto token = tokens[i].text;
    if (token == ")" || token == "}" || token == "]") {
      if (parents.size() < 2 ||
          closeOf(tokens[parents.back()].text) != token.front())
        error(tokens[i].line, "unmatched closing delimiter");
      parents.pop_back();
    } else {
      ++counts[parents.back()];
      if (closeOf(token)) {
        if (parents.size() > maxDepth)
          error(tokens[i].line, "too many nested delimiters");
        parents.push_back(i);
      }
    }
  }
  if (parents.size() != 1)
    error(tokens[parents.back()].line, "unclosed group");
  string data;
  data.reserve(tokens.size() * 3);
  put(data, counts.back());
  auto prev = text.data();
  unsigned line = 1;
  for (size_t i = 0; i < tokens.size(); ++i) {
    const auto &t = tokens[i];
    if (t.text == ")" || t.text == "}" || t.text == "]")
      continue;
    put(data, t.text.data() - prev);
    put(data, t.text.size());
    put(data, t.line - line);
    if (closeOf(t.text))
      put(data, counts[i]);
    prev = t.text.data() + t.text.size();
    line = t.line;
  }
  return data;
}

static std::shared_ptr<const std::vector<string>> cachedTokens(View source) {
  using namespace library_ir;
  if (!active || source.size() < 64)
    return {};
  const auto &index = active->byText;
  auto found = index.find(source);
  if (found == index.end())
    return {};
  const Unit &unit = *found->second;
  std::call_once(unit.once, [&] {
    struct Flat {
      vector<string> items;
      void begin(View text, unsigned, char) { items.emplace_back(text); }
      void end(char close) { items.emplace_back(1, close); }
    } flat;
    flat.items.reserve(unit.syntax.size() / 3);
    Syntax syntax{{unit.syntax}, unit.text};
    syntax.group(flat);
    syntax.finish();
    unit.flat = std::make_shared<const vector<string>>(std::move(flat.items));
  });
  return unit.flat;
}

std::shared_ptr<const std::vector<string>> sharedScalaTokens(View source) {
  if (auto compiled = cachedTokens(source))
    return compiled;
  return std::make_shared<const std::vector<string>>(scalaTokens(source));
}

std::vector<std::string> scalaTokens(std::string_view source) {
  if (auto compiled = cachedTokens(source))
    return *compiled;
  auto tokens = lex(source);
  tokens.pop_back();
  std::vector<std::string> result;
  result.reserve(tokens.size());
  for (const auto &t : tokens)
    result.emplace_back(t.text);
  return result;
}

std::string compileScala(std::string_view source, std::string_view moduleName,
                         const std::map<std::string, int> &params) {
  return Parser(source).compile(moduleName, params);
}
} // namespace native
