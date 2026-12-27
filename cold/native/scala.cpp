// A source elaborator for a restricted Scala/Chisel grammar. Scala Int
// expressions and for loops run here. Hardware expressions produce the same
// module records as DirectEvents.scala, including source-ordered connects.
#include "scala.h"

#include <algorithm>
#include <bit>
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
    } else if (letter(c)) {
      while (p < source.size() && (letter(source[p]) || digit(source[p])))
        ++p;
    } else if (digit(c)) {
      while (p < source.size() && digit(source[p]))
        ++p;
    } else if (at("===") || at("=/=")) {
      p += 3;
    } else if (at(":=") || at("<-") || at(">=") || at("<=") || at("&&") ||
               at("||")) {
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
  bool isInt() const { return bytes.empty(); }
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
    if (v.isInt() || v.type.lanes)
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
    auto id = fresh(hint.empty() ? (prefix.empty() ? "_T" : "_" + prefix + "_T")
                                 : hint);
    body.append(tag(5) + text(id) + rhs);
    return {type, reference(id)};
  }
  Value prim(View op, Type result, const Value &a, const Value &b,
             const string &hint = {}) {
    return node(result,
                tag(8) + text(op) + word(2) + a.bytes + b.bytes + word(0),
                hint);
  }
  Value literal(int n, bool isBool) {
    if (n < 0)
      fail("negative UInt literal");
    int bits = std::max(1, int(std::bit_width(unsigned(n))));
    return {{bits, isBool}, tag(5) + word(bits) + text(std::to_string(n))};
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

  Value atom() {
    if (take("(")) {
      auto v = expression();
      expect(")");
      return v;
    }
    if (peek().empty())
      fail("unexpected end of expression");
    if (digit(peek().front())) {
      auto s = tokens[pos++].text;
      int n = 0;
      if (std::from_chars(s.data(), s.data() + s.size(), n).ec != std::errc())
        fail("invalid integer");
      return host(n);
    }
    auto id = identifier();
    if (auto it = ints.find(id); it != ints.end())
      return host(it->second);
    if (id == "true" || id == "false") {
      expect(".");
      expect("B");
      return literal(id == "true", true);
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
      boolean(a);
      scalar(c);
      return node({std::max(b.type.width, c.type.width),
                   b.type.boolean && c.type.boolean},
                  tag(7) + a.bytes + b.bytes + c.bytes);
    }
    return lookup(id);
  }

  static int precedence(View op) {
    if (op == "|" || op == "||")
      return 1;
    if (op == "&" || op == "&&")
      return 2;
    if (op == "===" || op == "=/=")
      return 3;
    if (op == "<" || op == ">" || op == "<=" || op == ">=")
      return 4;
    if (op == "+" || op == "-")
      return 5;
    if (op == "*" || op == "/" || op == "%")
      return 6;
    return 0;
  }

  Value binary(View op, const Value &a, const Value &b) {
    if (a.isInt() || b.isInt()) {
      int64_t x = integer(a), y = integer(b);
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
        if (take("U"))
          v = literal(integer(v), false);
        else if (take("asUInt") && v.type.lanes)
          v = pack(v, 0, v.type.lanes, "");
        else
          fail("unsupported signal conversion");
      } else if (take("(")) {
        auto idx = expression();
        expect(")");
        v = subscript(v, idx);
      } else if (precedence(peek()) >= minPrecedence) {
        auto op = tokens[pos++].text;
        auto rhs = expression(precedence(op) + 1);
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

  void declare() {
    auto name = identifier();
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
    auto first = integer(expression());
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
    if (module) {
      bundle = ioBundle();
      separator();
    }
    while (!take("}")) {
      prefix.clear();
      if (module && take("val"))
        declare();
      else if (take("when"))
        branch();
      else if (take("for"))
        unroll();
      else
        connect();
      separator();
    }
  }

  string bundle;

public:
  explicit Parser(View source) : tokens(lex(source)) {}

  string compile(View name, const std::map<string, int> &params) {
    if (name.empty())
      fail("empty class name");
    for (size_t i = 0; i + 1 < tokens.size(); ++i) {
      if (tokens[i].text != "class" || tokens[i + 1].text != name)
        continue;
      if (pos)
        fail("ambiguous class " + string(name));
      pos = i + 2;
    }
    if (!pos)
      fail("missing class " + string(name));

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
    expect("extends");
    if (implicit) {
      expect("BoomModule");
      expect("(");
      expect(")");
      expect("(");
      expect("p");
      expect(")");
      for (auto &[id, value] : params) {
        if (id != "nRasEntries" && id != "vaddrBitsExtended")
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

std::string compileScala(std::string_view source, std::string_view moduleName,
                         const std::map<std::string, int> &params) {
  return Parser(source).compile(moduleName, params);
}
} // namespace native
