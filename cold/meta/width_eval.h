#pragma once

#include "regfile.h"
#include <limits>

namespace native::upstream::elab {

using Widths = std::map<string, int>;

// Host integer expressions in Chisel types are evaluated before allocating
// hardware. Binding names include selections from the implicit parameter scope.
// A width can be zero (e.g. no debug contexts), and negative intermediate
// values are legal. Bound arithmetic before using any result as an allocation.
class WidthExpr {
  const Widths &env;
  static int checked(int64_t x) {
    require(x >= std::numeric_limits<int>::min() &&
                x <= std::numeric_limits<int>::max(),
            "integer overflow in Chisel type");
    return int(x);
  }

  static int logarithm(int v, bool up = false) {
    require(v > 0, "non-positive argument to log2");
    return std::max(int(up), int(std::bit_width(unsigned(v - 1))));
  }

  // Binary operator precedence follows the leading character in Scala.
  static int rank(string_view op) {
    if (op == "max" || op == "min")
      return 1;
    if (op == "|" || op == "||")
      return 2;
    if (op == "^")
      return 3;
    if (op == "&" || op == "&&")
      return 4;
    if (op == "==" || op == "!=")
      return 5;
    if (op == "<" || op == ">" || op == "<=" || op == ">=" || op == "<<" ||
        op == ">>")
      return 6;
    if (op == "+" || op == "-")
      return 7;
    if (op == "*" || op == "/" || op == "%")
      return 8;
    return 0;
  }

  static int binary(string_view op, int64_t a, int64_t b) {
    if (op == "+")
      return checked(a + b);
    if (op == "-")
      return checked(a - b);
    if (op == "*")
      return checked(a * b);
    if (op == "/" || op == "%") {
      require(b != 0, "division by zero in Chisel type");
      return checked(op == "/" ? a / b : a % b);
    }
    if (op == "<<" || op == ">>") {
      require(b >= 0 && b < 32, "invalid shift in Chisel type");
      return checked(op == "<<" ? a * (int64_t(1) << b) : (a >> b));
    }
    if (op == "|")
      return int(a | b);
    if (op == "&")
      return int(a & b);
    if (op == "^")
      return int(a ^ b);
    if (op == "||")
      return a || b;
    if (op == "&&")
      return a && b;
    if (op == "==")
      return a == b;
    if (op == "!=")
      return a != b;
    if (op == "<")
      return a < b;
    if (op == ">")
      return a > b;
    if (op == "<=")
      return a <= b;
    if (op == ">=")
      return a >= b;
    if (op == "max")
      return int(std::max(a, b));
    if (op == "min")
      return int(std::min(a, b));
    reject("unknown operator in width expression");
  }

  int atom(Reader &r, unsigned depth, bool active) const {
    require(depth < 256, "nested width expressions");
    if (r.take("!"))
      return !atom(r, depth + 1, active);
    if (r.take("-"))
      return checked(-int64_t(atom(r, depth + 1, active)));
    if (r.take("+"))
      return atom(r, depth + 1, active);
    if (r.take("if")) {
      auto test = r.need("(");
      bool taken = active && evaluate(test, depth + 1);
      int yes = expr(r, 1, depth + 1, taken);
      r.need("else");
      int no = expr(r, 1, depth + 1, active && !taken);
      return taken ? yes : no;
    }
    if (r.is("(")) {
      Code nested = r.next().args;
      return active ? evaluate(nested, depth + 1) : 0;
    }
    bool ctor = r.take("new");
    auto key = r.next().text;
    if (key == "true" || key == "false")
      return key == "true";
    if (std::isdigit(static_cast<unsigned char>(key.at(0))))
      return active ? number(key) : 0;
    while (r.code.size() > 1 && r.is(".") && r.code[1].text != "W" &&
           r.code[1].text != "log2" && r.code[1].text != "toInt" &&
           (key == "math" || key == "scala.math" ||
            env.contains(key + "." + r.code[1].text) ||
            (r.code[1].text != "max" && r.code[1].text != "min"))) {
      r.next();
      key += "." + r.next().text;
    }
    if (ctor) {
      if (r.is("(")) {
        auto args = r.need("(");
        require(!active || args.empty(),
                "unbound constructor arguments in width");
      }
      if (!key.ends_with(".getWidth")) {
        r.need(".");
        r.need("getWidth");
        key += ".getWidth";
      }
    } else if (r.is("(")) {
      auto args = split(r.next().args);
      if (key == "List" || key == "Seq") {
        r.need(".");
        key = r.next().text;
      }
      if (!active)
        return 0;
      if ((key == "log2Ceil" || key == "log2Up" || key == "log2Floor") &&
          args.size() == 1) {
        int value = evaluate(args[0], depth + 1);
        if (key == "log2Floor") {
          require(value > 0, "non-positive log2Floor");
          return int(std::bit_width(unsigned(value))) - 1;
        }
        return logarithm(value, key == "log2Up");
      }
      if (key.starts_with("math."))
        key.erase(0, 5);
      if (key.starts_with("scala.math."))
        key.erase(0, 11);
      if ((key == "max" || key == "min") && !args.empty()) {
        int v = evaluate(args.front(), depth + 1);
        for (size_t i = 1; i < args.size(); ++i)
          v = binary(key, v, evaluate(args[i], depth + 1));
        return v;
      }
      reject("unknown width function " + key);
    }
    if (!active)
      return 0;
    auto found = env.find(key);
    if (found == env.end())
      reject("unbound width parameter " + key);
    return found->second;
  }

  int expr(Reader &r, int minRank, unsigned depth, bool active) const {
    require(depth < 256, "nested width expressions");
    auto left = atom(r, depth, active);
    while (!r.code.empty()) {
      if (r.take(".")) {
        if (r.take("log2")) {
          if (active)
            left = logarithm(left);
        } else if (r.is("max") || r.is("min")) {
          const auto &op = r.next().text;
          auto rhs = r.need("(");
          if (active)
            left = binary(op, left, evaluate(rhs, depth + 1));
        } else if (!r.take("toInt"))
          r.need("W");
        continue;
      }
      auto &op = r.code.front().text;
      int prec = rank(op);
      if (prec < minRank)
        break;
      r.next();
      bool live = active && !(op == "&&" && !left) && !(op == "||" && left);
      auto right = expr(r, prec + 1, depth + 1, live);
      if (active)
        left = binary(op, left, right);
    }
    return left;
  }

public:
  explicit WidthExpr(const Widths &e) : env(e) {}
  int evaluate(Code c, unsigned depth = 0) const {
    Reader r{c};
    if (r.take("width")) {
      if (!r.take("="))
        r.code = c;
    }
    int value = expr(r, 1, depth, true);
    r.done();
    return value;
  }
};

inline int evalWidth(Code expr, const Widths &env) {
  return WidthExpr(env).evaluate(expr);
}

// Evaluate a Scala match over one host integer or tuple. A case can bind
// multiple dimensions, as in the PTBR mode and address-space widths.
inline vector<int> widthMatch(Code c, const Widths &env) {
  auto index = find(c, "match");
  require(index < c.size(), "expected width match");
  auto unpack = [](Code code) {
    if (code.size() == 1 && code[0].text == "(")
      return split(code.front().args);
    return vector<Code>{code};
  };
  Code test = c.first(index);
  if (test.size() == 1 && test[0].text == "(") {
    Reader annotated{test.front().args};
    if (annotated.code.size() > 1 && annotated.code[1].text == ":") {
      test = annotated.code.first(1);
      annotated.next();
      annotated.need(":");
      annotated.need("@");
      annotated.need("unchecked");
      annotated.done();
    }
  }
  vector<int> values;
  for (auto term : unpack(test))
    values.push_back(evalWidth(term, env));
  Reader expr{c.subspan(index + 1)};
  Reader cases{expr.need("{")};
  expr.done();
  while (cases.take("case")) {
    auto arrow = find(cases.code, "=>");
    auto patterns = unpack(cases.code.first(arrow));
    require(patterns.size() == values.size(), "width pattern arity");
    bool match = true;
    for (size_t i = 0; i < values.size(); ++i) {
      auto pattern = patterns[i];
      if (pattern.size() == 1 && pattern.front().text == "_")
        continue;
      match &= values[i] == evalWidth(pattern, env);
    }
    cases.code = cases.code.subspan(arrow);
    cases.need("=>");
    auto n = std::min(find(cases.code, "case"), find(cases.code, ";"));
    if (match) {
      vector<int> result;
      for (auto item : unpack(cases.code.first(n)))
        result.push_back(evalWidth(item, env));
      return result;
    }
    cases.code = cases.code.subspan(n);
    cases.take(";");
  }
  reject("unmatched width expression");
}

} // namespace native::upstream::elab
