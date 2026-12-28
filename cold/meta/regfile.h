#pragma once
#include "generator.h"
namespace native::upstream {
void regfileClasses(std::set<string> &, const Boundary &);
void buildRegfile(Program &, const Tree &, const Boundary &,
                  const Value &tileParams);
} // namespace native::upstream

// Shared Scala expression evaluator for register files and issue logic.
#include <bit>
#include <charconv>
#include <functional>
#include <span>
#include <sstream>

namespace native::upstream::elab {

struct Node {
  string text;
  unsigned line;
  vector<Node> args;
};
using Code = std::span<const Node>;

[[noreturn]] inline void reject(const string &reason) {
  throw std::runtime_error("native Chisel: " + reason);
}

// Keep line numbers for Chisel assertion messages. Use the frontend's lexer
// for comments, quoted text and operators, including the wrapping generators.
struct Source {
  vector<string> lines;
  vector<Node> root;
  Source() = default;
  explicit Source(const fs::path &path) {
    auto text = readSource(path);
    std::istringstream input(text);
    for (string line; std::getline(input, line);)
      lines.push_back(line);
    struct Builder {
      vector<vector<Node> *> stack;
      void begin(string_view token, unsigned line, char close) {
        auto &group = *stack.back();
        if (!group.empty() &&
            ((group.back().text == ">" && token == ">") ||
             (group.back().text == "!" && token == "=") ||
             (group.back().text == "<" && token == ">"))) {
          group.back().text += token;
        } else {
          group.push_back({string(token), line, {}});
          if (close)
            stack.push_back(&group.back().args);
        }
      }
      void end(char close) {
        if (stack.size() == 1)
          reject("unbalanced scopes");
        stack.pop_back();
        if (library_ir::closeOf(stack.back()->back().text) != close)
          reject("mismatched delimiters");
      }
    } builder{{&root}};
    if (const auto *unit = library_ir::lookup(path)) {
      library_ir::Syntax syntax{{unit->syntax}, unit->text};
      syntax.group(builder);
      syntax.finish();
      return;
    }
    auto tokens = native::scalaTokens(text);
    size_t pos = 0;
    unsigned line = 1;
    auto advance = [&] {
      if (pos >= text.size())
        reject("source location lost");
      line += text[pos++] == '\n';
    };
    for (auto &token : tokens) {
      for (;;) {
        string_view tail(text.data() + pos, text.size() - pos);
        if (tail.starts_with("//")) {
          while (pos < text.size() && text[pos] != '\n')
            advance();
        } else if (tail.starts_with("/*")) {
          int d = 1;
          pos += 2;
          while (d) {
            auto rest = string_view(text).substr(pos);
            if (rest.starts_with("/*")) {
              ++d;
              pos += 2;
            } else if (rest.starts_with("*/")) {
              --d;
              pos += 2;
            } else
              advance();
          }
        } else if (!tail.empty() &&
                   std::isspace(static_cast<unsigned char>(tail[0])))
          advance();
        else
          break;
      }
      if (!string_view(text).substr(pos).starts_with(token))
        reject("cannot align token " + token);
      if (token == ")" || token == "]" || token == "}")
        builder.end(token.front());
      else
        builder.begin(token, line, library_ir::closeOf(token));
      for (size_t i = 0; i < token.size(); ++i)
        advance();
    }
    if (builder.stack.size() != 1)
      reject("incomplete source");
  }
};

struct Reader {
  Code code;
  bool is(string_view word) const {
    return !code.empty() && code.front().text == word;
  }
  const Node &next() {
    if (code.empty())
      reject("missing operand");
    auto &n = code.front();
    code = code.subspan(1);
    return n;
  }
  bool take(string_view w) {
    if (!is(w))
      return false;
    next();
    return true;
  }
  Code need(string_view w) {
    if (!is(w))
      reject("expected " + string(w) + " before " +
             (code.empty() ? "end" : code.front().text));
    return next().args;
  }
  void done() const {
    if (!code.empty())
      reject("unexpected " + code[0].text + " on line " +
             to_string(code[0].line));
  }
};

inline size_t find(Code s, string_view word) {
  size_t i = 0;
  while (i < s.size() && s[i].text != word)
    ++i;
  return i;
}
inline vector<Code> split(Code s) {
  vector<Code> result;
  while (!s.empty()) {
    size_t i = find(s, ",");
    if (!i)
      reject("empty argument");
    result.push_back(s.first(i));
    if (i == s.size())
      break;
    s = s.subspan(i + 1);
  }
  return result;
}
inline Code statement(Code &s) {
  if (s.empty())
    reject("missing statement");
  size_t n = 1;
  while (n < s.size() && s[n].line == s[0].line && s[n].text != ";")
    ++n;
  if (n + 1 < s.size() && s[n].text == "else")
    n += 2;
  if (s[0].text == "for" && n == 2 && n < s.size() && s[n].text == "{")
    ++n;
  auto part = s.first(n);
  s = s.subspan(n);
  if (!s.empty() && s[0].text == ";")
    s = s.subspan(1);
  return part;
}
inline Code definition(Code body, string_view key, string_view label = "val") {
  for (size_t i = 0; i + 2 < body.size(); ++i) {
    if (body[i].text != label || body[i + 1].text != key)
      continue;
    auto s = body.subspan(i);
    auto decl = statement(s);
    auto e = find(decl, "=");
    if (e < decl.size())
      return decl.subspan(e + 1);
  }
  reject("missing initializer for " + string(key));
}
inline Code classDecl(Code s, string_view name) {
  for (size_t i = 0; i + 1 < s.size(); ++i)
    if ((s[i].text == "class" || s[i].text == "trait") && s[i + 1].text == name)
      return s.subspan(i + 2);
  reject("missing " + string(name));
}
inline Code classBody(Code s, string_view name) {
  auto rest = classDecl(s, name);
  auto n = find(rest, "{");
  if (n == rest.size())
    reject("missing body of " + string(name));
  return rest[n].args;
}
inline int number(const string &s) {
  int x;
  auto end = s.data() + s.size();
  auto r = std::from_chars(s.data(), end, x);
  if (r.ec != std::errc() || r.ptr != end)
    reject("bad integer " + s);
  return x;
}
inline int width(int n) {
  if (n < 1 || n > 65536)
    reject("invalid array size");
  return std::bit_width(unsigned(n - 1));
}
inline string literal(int n, int w = 0) {
  if (n < 0)
    reject("negative UInt literal");
  if (!w)
    w = std::max(1, int(std::bit_width(unsigned(n))));
  if (w < int(std::bit_width(unsigned(n))))
    reject("UInt literal exceeds declared width");
  return to_string(n) + ".U(" + to_string(w) + ".W)";
}
inline string flat(const string &path) {
  string result;
  for (auto c : path)
    if (c != ']')
      result += (c == '.' || c == '[') ? '_' : c;
  return result;
}
struct Val {
  enum Kind { Int, Sig, Type, List, Mem, Inst, Label, None, Product } kind;
  string name;
  int n;
  vector<Val> seq;
  std::map<string, Val> fields;
  explicit Val(Kind k, string id = {}, int number = 0)
      : kind(k), name(std::move(id)), n(number) {}
  Val(int x = 0) : Val(Int, {}, x) {}
  int integer() const {
    if (kind != Int)
      reject("expected Scala Int, got " + name);
    return n;
  }
  string signal() const {
    if (kind != Sig)
      reject("expected hardware value, got " + name);
    return name;
  }
  int count() const {
    auto v = integer();
    if (v < 0 || v > 4096)
      reject("invalid loop bound");
    return v;
  }
  string key() const {
    string s = to_string(kind) + ":" + name + ":" + to_string(n);
    for (auto &[k, v] : fields)
      s += k + "=" + v.key();
    for (auto &v : seq)
      s += "[" + v.key() + "]";
    return s;
  }
};
using Env = std::map<string, Val>;

// Run ordinary Scala constructors at the boundary between expression
// evaluators. Only host values and linked Data types cross this boundary.
struct Application {
  string name;
  Code args;
};
void elaborateApplications(Program &, const fs::path &, const Env &,
                           const vector<Application> &,
                           const std::set<string> &types);
inline Val sig(string name, int w = 0) {
  return Val(Val::Sig, std::move(name), w);
}
inline Val type(string name) { return Val(Val::Type, std::move(name)); }
inline string variant(const string &base, int i) {
  return i == 1 ? base : base + "_Variant" + to_string(i);
}
const std::map<string, int> families = {
    {"FullyPortedRF", 5}, {"PartiallyPortedRF", 2}, {"BankedRF", 2}};

struct Factory {
  Program &p;
  Source source;
  string filename;
  explicit Factory(Program &p) : p(p) {}
  Factory(Program &p, const fs::path &file)
      : p(p), source(file), filename(file.filename().string()) {}
};

struct Eval {
  Factory &factory;
  Env env;
  Module *module = nullptr;
  std::map<string, unsigned> names;
  std::map<string, string> vectors;
  // External modules resolve to a linked specialization by their evaluated
  // Scala constructor arguments.
  std::function<string(const string &, const vector<Val> &)> link;
  std::function<bool(const string &, const string &)> connect;
  std::set<string> ports;
  std::set<string> packed;
  std::map<string, string> operationScope;
  string lambdaName;
  string lambdaScope;
  Val valueBlock(Code code, const string &scope, const string &bind);
  Val cat(const string &scope, std::span<const Val> data,
          const string &suffix = "");
  void generators(Code generators, Code body);
  Eval(Factory &factory, Env vars) : factory(factory), env(std::move(vars)) {}
  Module &m() {
    if (!module)
      reject("hardware outside module");
    return *module;
  }
  const Val &var(const string &key) const {
    auto it = env.find(key);
    if (it == env.end())
      reject("unbound " + key);
    return it->second;
  }
  int get(const string &key) const { return var(key).integer(); }
  string fresh(const string &s) { return numbered(s, names[s]++); }
  Val op(const string &scope, const string &rhs, const string &bind = "") {
    auto name = fresh(!bind.empty()   ? bind
                      : scope.empty() ? "_T"
                                      : "_" + flat(scope) + "_T");
    m().def(name, rhs);
    return sig(name);
  }
  Val bitsAt(const string &scope, const Val &a, int hi, int lo,
             const string &bind = {}) {
    if (lo < 0 || hi < lo)
      reject("invalid bit range");
    auto v = op(scope,
                "bits(" + a.signal() + ", " + to_string(hi) + ", " +
                    to_string(lo) + ")",
                bind);
    v.n = hi - lo + 1;
    return v;
  }
  Val popcount(const string &scope, std::span<const Val> v,
               const string &bind = {}) {
    if (v.size() == 0)
      return sig(literal(0));
    if (v.size() == 1)
      return v.front();
    auto a = popcount(scope, v.first(v.size() / 2));
    auto b = popcount(scope, v.subspan(v.size() / 2));
    auto sum = op(scope, "add(" + a.signal() + ", " + b.signal() + ")");
    return bitsAt(scope, sum, std::bit_width(v.size()) - 1, 0, bind);
  }
  vector<Val> expand(const string &scope, const Val &v, int n) {
    if (v.kind == Val::List)
      return v.seq;
    vector<Val> result;
    for (int i = 0; i < n; ++i)
      result.push_back(bitsAt(scope, v, i, i));
    return result;
  }
  Val mux1h(const string &scope, const Val &sel, const Val &data) {
    auto parts = data.seq;
    auto enables = expand(scope, sel, parts.size());
    if (enables.size() != parts.size() || parts.empty())
      reject("mux size mismatch");
    vector<Val> terms;
    for (size_t i = 0; i < parts.size(); ++i)
      terms.push_back(op(scope, "mux(" + enables[i].signal() + ", " +
                                    parts[i].signal() + ", " + literal(0) +
                                    ")"));
    auto r = terms.front();
    for (size_t i = 1; i < terms.size(); ++i)
      r = op(scope, "or(" + r.name + ", " + terms[i].name + ")");
    auto wire = fresh("_" + flat(scope) + "_WIRE");
    m().def(wire,
            "Wire(" +
                (parts[0].name.ends_with(".ready") ? "U1" : var("dType").name) +
                ")");
    m().assign(wire, r.name);
    return sig(wire);
  }
  Val access(const Val &mem, Val addr, const string &scope) {
    int w = width(mem.n);
    if (!addr.n)
      addr = op(scope, "or(" + addr.signal() + ", " + literal(0, w) + ")");
    if (!addr.n || addr.n > w)
      addr = bitsAt(scope, addr, w - 1, 0);
    auto port = fresh(scope.empty() ? "MPORT" : flat(scope) + "_MPORT");
    m().def(port,
            "memPort(" + mem.name + ", infer, " + addr.signal() + ", clock)");
    return sig(port);
  }
  void assertion(Code call, unsigned line) {
    auto parts = split(call);
    if (parts.size() != 1 && parts.size() != 2)
      reject("malformed assertion");
    auto predicate = expr(parts[0]).signal();
    auto reset = op("", "asUInt(reset)");
    auto active = op("", "eq(" + reset.name + ", " + literal(0) + ")");
    m().emit("when (" + active.name + ") {");
    auto failed = op("", "eq(" + predicate + ", " + literal(0) + ")");
    m().emit("when (" + failed.name + ") {");
    string text = "Assertion failed";
    if (parts.size() == 2) {
      auto msg = expr(parts[1]);
      if (msg.kind != Val::Label)
        reject("assertion requires string");
      text += ": " + msg.name;
    }
    auto &src = factory.source.lines.at(line - 1);
    auto at = src.find_first_not_of(" \t");
    text += "\\n    at " + factory.filename + ":" + to_string(line) + " " +
            src.substr(at) + "\\n";
    m().def(fresh("printf"), "printf(clock, \"" + text + "\")");
    m().emit("}");
    m().def(fresh("assert"), "assert(clock, " + predicate + ", \"\")");
    m().emit("}");
  }
  Val expr(Code s, const string &scope = "", const string &bind = "");
  Val each(const Val &seq, Code fn, const string &scope, const string &bind);
  Val binary(const string &op, const Val &a, const Val &b, const string &scope,
             const string &bind);
  void block(Code s);
  void stmt(Code s);
  Env arguments(Code args, Code params);
};

} // namespace native::upstream::elab
