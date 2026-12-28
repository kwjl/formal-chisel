#pragma once

#include "records.h"
#include "regfile.h"
#include "width_eval.h"

namespace native::upstream::elab {

// Evaluate the type side of a Scala constructor without emitting hardware.
// Record names identify Scala specializations in the linking environment.
// Member order, presence, orientation and element widths come from the code.
struct Layout {
  Records &records;
  Widths env;
  std::map<string, string> aliases;
  vector<string> anonymous;
  std::function<string(const string &, Code)> constructor;
  std::set<string> skip;
  std::map<string, string> overrides;
  std::map<string, vector<Widths>> sequences;
  using Parts = std::map<string, Code>;
  Parts templates, traits;
  // Stable specialization names are link symbols, never stored field layouts.
  std::map<string, std::map<vector<int>, string>> instances;

  explicit Layout(Records &records, Widths env = {})
      : records(records), env(std::move(env)) {}

  static string path(Reader &r) {
    string name = r.next().text;
    while (r.take("."))
      name += "." + r.next().text;
    return name;
  }
  static string simple(const string &name) {
    return name.substr(name.rfind('.') + 1);
  }
  static bool stripFlip(string &t) {
    if (!t.starts_with("flip "))
      return false;
    t.erase(0, 5);
    return true;
  }
  string alias(const string &name) const {
    auto it = aliases.find(name);
    if (it == aliases.end())
      it = aliases.find(simple(name));
    return it == aliases.end() ? "" : it->second;
  }
  void publish(const string &name, const vector<string> &decl) {
    auto [it, inserted] = records.emplace(name, decl);
    require(inserted || it->second == decl,
            "conflicting Scala constructors for " + name);
  }
  string nextName() {
    require(!anonymous.empty(), "missing anonymous Chisel record binding");
    auto name = anonymous.front();
    anonymous.erase(anonymous.begin());
    return name;
  }

  // Merge inherited declarations in Scala construction order. Only parents
  // supplied by the linking environment contribute fields. Parameter-only
  // mixins supply their public members via env. A common base is built once.
  vector<string> members(Code scope, const string &name,
                         const Parts &parents = {}) {
    vector<string> decl;
    std::set<string> active, built;
    auto visit = [&](auto &&self, Code root, const string &key) -> void {
      if (built.contains(key))
        return;
      require(active.insert(key).second, "cyclic Chisel inheritance at " + key);
      Reader header{classDecl(root, key)};
      while (!header.code.empty()) {
        if (header.is("class") || header.is("trait") || header.is("object"))
          break;
        if (header.is("{")) {
          auto local = fields(header.next().args);
          decl.insert(decl.end(), local.begin(), local.end());
          break;
        }
        if (header.take("extends") || header.take("with")) {
          auto id = simple(path(header));
          if (auto parent = parents.find(id); parent != parents.end()) {
            auto saved = env;
            auto args = header.is("(") ? header.next().args : Code{};
            bind(parent->second, id, args);
            auto formals = env;
            self(self, parent->second, id);
            // Keep inherited constants, but restore the child's lexical
            // bindings and discard the parent's private constructor arguments.
            for (auto &[name, value] : env)
              if (!formals.contains(name))
                saved.emplace(name, value);
            env = std::move(saved);
          }
        } else
          header.next();
      }
      active.erase(key);
      built.insert(key);
    };
    visit(visit, scope, name);
    return decl;
  }

  // Bind a Scala constructor once, sharing named/default argument semantics
  // between direct Scala calls and callers that already evaluated arguments.
  vector<int> bindFormals(Code formals, const string &name,
                          const vector<int> &pos,
                          std::map<string, int> named = {}) {
    vector<int> values;
    size_t i = 0;
    for (auto formal : split(formals)) {
      Reader f{formal};
      if (f.take("implicit"))
        break;
      f.take("val");
      auto id = f.next().text;
      f.need(":");
      bool boolean = f.take("Boolean");
      if (!boolean)
        f.need("Int");
      int n;
      if (i < pos.size())
        n = pos[i++];
      else if (auto it = named.find(id); it != named.end()) {
        n = it->second;
        named.erase(it);
      } else {
        f.need("=");
        n = evalWidth(f.code, env);
      }
      require(!boolean || n == 0 || n == 1, "expected Boolean parameter " + id);
      values.push_back(n);
      env[id] = n;
    }
    require(i == pos.size() && named.empty(),
            "unexpected constructor argument in " + name);
    return values;
  }
  void parameterize(Code scope, const string &name, const vector<int> &args) {
    Reader ctor{classDecl(scope, name)};
    bindFormals(ctor.is("(") ? ctor.next().args : Code{}, name, args);
  }
  vector<int> bind(Code source, const string &name, Code args) {
    std::map<string, int> named;
    vector<int> pos;
    for (auto arg : split(args)) {
      if (arg.size() >= 3 && arg[1].text == "=")
        require(
            named.emplace(arg[0].text, evalWidth(arg.subspan(2), env)).second,
            "duplicate named argument in " + name);
      else {
        require(named.empty(),
                "positional argument after named argument in " + name);
        pos.push_back(evalWidth(arg, env));
      }
    }
    Reader ctor{classDecl(source, name)};
    return bindFormals(ctor.is("(") ? ctor.next().args : Code{}, name, pos,
                       std::move(named));
  }

  size_t depth = 0;
  string instantiate(const string &name, Code args, const Parts &parents = {}) {
    auto scope = templates.at(name);
    Layout nested = *this;
    auto inputs = nested.bind(scope, name, args);
    auto &variants = instances[name];
    if (auto v = variants.find(inputs); v != variants.end()) {
      require(records.contains(v->second), "recursive record " + v->second);
      return v->second;
    }
    // One shared type for all sites having the same actual arguments.
    require(variants.size() < 65536,
            "excessive record specializations for " + name);
    auto symbol =
        variants.empty() ? name : name + "_" + to_string(variants.size() + 1);
    variants.emplace(inputs, symbol);
    require(++nested.depth <= 128, "excessive recursive constructors");
    nested.instances = instances;
    nested.skip.clear();
    nested.overrides.clear();
    nested.anonymous.clear();
    publish(symbol, nested.members(scope, name, parents));
    instances = std::move(nested.instances);
    return symbol;
  }

  string mixed(Code args, bool passive) {
    Reader r{args};
    auto receiver = path(r);
    require(receiver.ends_with(".map"), "expected collection.map in MixedVec");
    receiver.resize(receiver.size() - 4);
    auto seq = sequences.find(receiver);
    require(seq != sequences.end(), "unbound collection " + receiver);
    Reader fn{r.need("(")};
    r.done();
    const auto &variable = fn.next().text;
    fn.need("=>");
    auto name = nextName();
    vector<string> members;
    auto outer = env;
    for (const auto &entry : seq->second) {
      for (auto &[k, value] : entry)
        env[variable + "." + k] = value;
      string t = data(fn.code, passive);
      auto flip = stripFlip(t);
      members.push_back((flip ? "flip " : "") + to_string(members.size()) +
                        ": " + t);
      env = outer;
    }
    // MixedVec exposes a Record with numeric keys in descending order.
    std::reverse(members.begin(), members.end());
    publish(name, members);
    return name;
  }

  string data(Code rhs, bool passive = false) {
    Reader r{rhs};
    if (r.take("if")) {
      auto when = evalWidth(r.need("("), env);
      auto end = find(r.code, "else");
      require(end < r.code.size(), "expected else in bundle expression");
      return data(when ? r.code.first(end) : r.code.subspan(end + 1), passive);
    }
    if ((r.is("{") || r.is("(")) && r.code.size() == 1)
      return data(r.next().args, passive);
    // A disabled optional field never evaluates its generator.
    for (size_t i = 1; i + 2 < rhs.size(); ++i)
      if (rhs[i].text == "." && rhs[i + 1].text == "option" &&
          rhs[i + 2].text == "(") {
        require(i + 3 == rhs.size(), "unexpected operation after option");
        return evalWidth(rhs.first(i), env) ? data(rhs[i + 2].args, passive)
                                            : "";
      }
    bool fresh = r.take("new");
    string ref = path(r);
    if (ref.ends_with(".cloneType"))
      ref.resize(ref.size() - 10);
    string id = simple(ref);
    bool call = r.is("(");
    Code args = call ? r.next().args : Code{};
    if (ref == "Option.when" || ref == "Option.unless") {
      auto field = r.need("(");
      r.done();
      bool enabled = evalWidth(args, env);
      return enabled == (ref == "Option.when") ? data(field, passive) : "";
    }
    if (fresh) {
      while (r.take("(")) {
      } // curried implicit parameter lists
      if (r.is("{")) {
        auto sub = r.need("{");
        r.done();
        auto name = nextName();
        auto nested = *this;
        nested.skip.clear();
        nested.overrides.clear();
        auto decl = nested.fields(sub, passive);
        anonymous = std::move(nested.anonymous);
        instances = std::move(nested.instances);
        publish(name, decl);
        return name;
      }
    }
    r.done();
    if (id == "None" || id == "null")
      return {};
    if (id == "IO" || id == "Wire" || id == "Some" || id == "chiselTypeOf")
      return data(args, passive);
    if (id == "Input" || id == "Output" || id == "Flipped") {
      string t = data(args, passive || id != "Flipped");
      auto flip = stripFlip(t);
      if (t.empty() || passive)
        return t;
      return (id == "Input" || (id == "Flipped" && !flip)) ? "flip " + t : t;
    }
    if (id == "Vec") {
      auto parts = split(args);
      require(parts.size() == 2, "Vec expects a size and element generator");
      int n = evalWidth(parts[0], env);
      require(n >= 0 && n <= 65536, "Vec length out of range");
      string element = data(parts[1], passive);
      bool flip = stripFlip(element);
      require(!element.empty(), "missing Vec element");
      return string(flip ? "flip " : "") + "Vec(" + to_string(n) + ", " +
             element + ")";
    }
    if (id == "MixedVec")
      return mixed(args, passive);
    // Named types may be shared between Flipped and Input/Output sites,
    // and their definitions can follow this class. Defer coercion until
    // the resolver can see all nested records.
    auto named = [passive](string t) {
      return passive ? "Passive(" + t + ")" : t;
    };
    if (id == "Valid" || id == "ValidIO" || id == "Decoupled" ||
        id == "DecoupledIO") {
      auto t = data(args);
      require(!t.empty() && !t.starts_with("flip "),
              "invalid payload for " + id);
      string wrapper =
          (id.starts_with("Valid") ? "Valid_" : "DecoupledIO_") + t;
      auto mapping = alias(wrapper);
      return named(mapping.empty() ? wrapper : mapping);
    }
    if (id == "Bool")
      return "U1";
    if (id == "Clock" || id == "Reset" || id == "AsyncReset")
      return id;
    if (id == "UInt" || id == "SInt" || id == "Bits") {
      string kind = id == "SInt" ? "S" : "U";
      if (args.empty())
        return kind;
      auto n = evalWidth(args, env);
      require(n >= 0 && n <= 65536, "Chisel width out of range");
      return kind + to_string(n);
    }
    auto name = alias(ref);
    if (!name.empty())
      return named(name);
    if (fresh && templates.contains(id))
      return named(instantiate(id, args, traits));
    if (constructor && (fresh || call)) {
      auto t = constructor(id, args);
      if (!t.empty())
        return named(t);
    }
    require(fresh, "unknown Chisel data " + ref);
    return named(id);
  }

  vector<string> fields(Code body, bool passive = false) {
    vector<string> decl;
    std::set<string> seen;
    for (size_t i = 0; i + 1 < body.size(); ++i) {
      if (body[i].text != "val" || body[i + 1].text == "(")
        continue;
      const auto &name = body[i + 1].text;
      if (skip.contains(name))
        continue;
      auto j = i + 2;
      if (j < body.size() && body[j].text == ":")
        while (j < body.size() && body[j].text != "=" &&
               body[j].line == body[i].line)
          ++j;
      if (j >= body.size() || body[j].text != "=")
        continue; // abstract member
      ++j;
      auto k = j;
      while (k < body.size()) {
        if (body[k].text == ";" || body[k].text == "val" ||
            body[k].text == "def")
          break;
        if (k > j && body[k].line > body[k - 1].line && body[k].text != "." &&
            body[k].text != "else" && body[k - 1].text != "else" &&
            !(k == j + 2 && body[j].text == "if"))
          break;
        ++k;
      }
      auto expr = body.subspan(j, k - j);
      require(!expr.empty(), "missing initializer " + name);
      auto &first = expr.front().text;
      if (first.starts_with("\""))
        continue;
      try {
        string t;
        if (auto it = overrides.find(name); it != overrides.end())
          t = it->second;
        else if (std::isdigit(static_cast<unsigned char>(first.front())) ||
                 first == "log2Ceil" || first == "log2Up" ||
                 (expr.size() == 1 && env.contains(first))) {
          env[name] = evalWidth(expr, env);
          continue;
        } else
          t = data(expr, passive);
        if (t.empty())
          continue;
        auto flip = stripFlip(t);
        require(seen.insert(name).second, "duplicate Chisel field " + name);
        decl.push_back((flip ? "flip " : "") + name + ": " + t);
      } catch (const std::exception &e) {
        reject("field " + name + " on line " + to_string(body[i].line) + ": " +
               e.what());
      }
    }
    return decl;
  }
};
} // namespace native::upstream::elab
