// Source-set elaboration. Only declarations reachable from the chosen top are
// evaluated. Class and method bodies are spans into the original syntax tree.
// Hardware is emitted at the point where a Scala expression constructs Data.
#include "cache_units.h"
#include "regfile.h"
#include "rename_link.h"
#include "rocket_tile.h"
#include <cmath>
#include <deque>
#include <utility>

namespace native::upstream {
namespace {
using namespace elab;
using std::map;
using std::pair;
using std::set;

const map<string, int> precedence = {
    {"flatMap", 1}, {"contains", 1}, {"until", 1}, {"to", 1},  {"by", 1},
    {"zip", 1},     {"max", 1},      {"min", 1},   {"map", 1}, {"filter", 1},
    {"foreach", 1}, {"reduce", 1},   {"||", 2},    {"|", 2},   {"^", 3},
    {"&&", 4},      {"&", 4},        {"==", 5},    {"!=", 5},  {"===", 5},
    {"=/=", 5},     {"<", 6},        {"<=", 6},    {">", 6},   {">=", 6},
    {">==", 6},     {"<<", 6},       {">>", 6},    {"->", 8},  {":+", 8},
    {"+:", 8},      {"++", 8},       {"+", 8},     {"-", 8},   {"+&", 8},
    {"-&", 8},      {"+%", 8},       {"-%", 8},    {"*", 9},   {"/", 9},
    {"%", 9},       {"##", 10}};

// The shared Scala lexer also serves simpler one-class compilers. Recover
// composite operators used by this dialect before splitting statements.
void operators(vector<Node> &nodes, unsigned depth = 0) {
  require(depth <= 256, "nested Scala syntax exceeds expansion limit");
  vector<Node> out;
  for (auto &n : nodes) {
    if (!n.args.empty())
      operators(n.args, depth + 1);
    if (!out.empty() && out.back().line == n.line) {
      auto together = out.back().text + n.text;
      if (together == "+&" || together == "-&" || together == "+%" ||
          together == "-%" || together == ">==" || together == "::" ||
          together == ":+" || together == "+=") {
        out.back().text = together;
        continue;
      }
    }
    out.push_back(std::move(n));
  }
  nodes = std::move(out);
}
Code statementOf(Code &body) {
  require(!body.empty(), "expected Scala statement");
  size_t j = 1;
  while (j < body.size()) {
    auto &a = body[j - 1], &b = body[j];
    if (b.text == ";")
      break;
    // Group nodes store the opening line. A curried call can continue
    // directly after a multiline argument list.
    if (a.text == "(" && b.text == "(" && !a.args.empty() &&
        a.args.back().line > a.line && a.args.back().line + 1 >= b.line) {
      ++j;
      continue;
    }
    if (a.text != "class" && a.text != "object" && a.text != "trait" &&
        b.line != a.line && b.text != "." && b.text != "else" &&
        b.text != "{" && b.text != ":" && b.text != "with" &&
        b.text != "extends" && a.text != "=" && a.text != "." &&
        a.text != ":=" && a.text != "<>" && a.text != "=>" &&
        a.text != "else" && !precedence.contains(a.text) &&
        !precedence.contains(b.text) &&
        !(j >= 2 && a.text == "(" &&
          (body[j - 2].text == "if" || body[j - 2].text == "for" ||
           body[j - 2].text == "when")))
      break;
    ++j;
  }
  auto part = body.first(j);
  while (j < body.size() && body[j].text == ";")
    ++j;
  body = body.subspan(j);
  return part;
}
string ident(const string &s) {
  require(!s.empty() && !std::isdigit(static_cast<unsigned char>(s[0])),
          "invalid identifier " + s);
  return program_detail::name(s);
}
string vecType(int n, const string &t) {
  return "Vec(" + to_string(n) + ", " + t + ")";
}
bool vectorType(const string &t) { return t.starts_with("Vec("); }
string element(const string &t) {
  require(vectorType(t), "expected Vec, got " + t);
  auto n = t.find(", ") + 2;
  return t.substr(n, t.size() - n - 1);
}
int length(const string &t) {
  require(vectorType(t), "expected Vec, got " + t);
  return number(t.substr(4, t.find(',') - 4));
}

struct Scope;
// Values are Scala objects, collections, closures and constants, or Chisel
// hardware and Data types. A signal's name is its path in the module, whereas
// an object's members live in its lexical scope. Source spans and scopes are
// owned by the Interpreter arena and remain stable throughout expansion.
struct ValueRef {
  enum Kind {
    Unit,
    Int,
    Text,
    Signal,
    Data,
    List,
    Object,
    Function,
    Option,
    Instance,
    Memory,
    Params,
    Real,
    Pattern,
    Wide
  } kind = Unit;
  int64_t i = 0;
  double decimal = 0;
  string name, ty;
  bool flip = false, lazy = false, unforcedLiteral = false;
  // Port identity belongs to the value, not its module-local emitted name.
  bool memoryPort = false, uintLiteral = false, sintLiteral = false;
  int registerInputWidth = 0;
  vector<ValueRef> items;
  Scope *env = nullptr;
  Code expr, pattern;
  vector<Code> groups;
  ValueRef() = default;
  ValueRef(int64_t x) : kind(Int), i(x) {}
  ValueRef(Kind k, string s = {}, string t = {})
      : kind(k), name(std::move(s)), ty(std::move(t)) {}
  int64_t host() const {
    require(kind == Int, "expected Scala integer or Boolean, got " + name);
    return i;
  }
  int count(int max = 65536) const {
    require(host() >= 0 && i <= max, "Scala size out of range");
    return int(i);
  }
  bool truth() const {
    require(host() == 0 || i == 1, "expected Scala Boolean");
    return i;
  }
  string ref() const {
    require(kind == Signal, "expected hardware, got " + name);
    return name;
  }
  string type() const {
    require(kind == Data || kind == Signal,
            "expected Chisel Data, got " + name);
    return ty;
  }
  ValueRef asType() const {
    ValueRef x(Data, "", type());
    x.flip = flip;
    return x;
  }
};
using V = ValueRef;
V real(double d) {
  require(std::isfinite(d), "invalid floating point value");
  V x(V::Real);
  x.decimal = d;
  return x;
}
double numeric(const V &x) {
  return x.kind == V::Real ? x.decimal : double(x.host());
}
V hw(string name, string ty = "U1") {
  return V(V::Signal, std::move(name), std::move(ty));
}
V data(string ty, bool flip = false) {
  V x(V::Data, "", std::move(ty));
  x.flip = flip;
  return x;
}
V list(vector<V> xs) {
  V x(V::List);
  x.items = std::move(xs);
  return x;
}
V lit(int64_t n, int w = 0, bool sign = false) {
  require(sign || n >= 0, "negative UInt literal");
  auto min =
      std::max(1, int(std::bit_width(uint64_t(n < 0 ? ~n : n))) + int(sign));
  if (w == 0)
    w = min;
  require(w >= min && w <= 65536, "literal width mismatch");
  auto width = to_string(w);
  auto value = hw((sign ? "(" + to_string(n) + ").S(" : to_string(n) + ".U(") +
                      width + ".W)",
                  (sign ? "S" : "U") + width);
  value.uintLiteral = !sign;
  value.sintLiteral = sign;
  value.i = n;
  return value;
}

struct Scope {
  size_t id = 0;
  Scope *outer = nullptr;
  map<string, V> vars;
  set<string> mutableVars;
  vector<pair<string, V>> fields;
  bool bundle = false;
  Scope *lookup(const string &key) {
    for (auto *s = this; s; s = s->outer)
      if (s->vars.contains(key))
        return s;
    return nullptr;
  }
};
struct ConstructorPlan;
struct Decl {
  string name, kind, path;
  bool product = false;
  Code constructor, context, parents, body;
  const ConstructorPlan *plan = nullptr;
};
struct Formal {
  string name;
  bool mut;
  Code type, fallback;
};
struct Method {
  string name;
  bool lazy, overrides;
  vector<Code> groups;
  Code expr;
};
// At compile time separate bindings that enter scope before any hardware
// is constructed from the ordered statements with elaboration side effects.
// A method's lexical environment is always captured at instance creation.
struct BlockPlan {
  vector<Decl> locals;
  vector<Method> methods;
  vector<Code> work;
};
struct ConstructorPlan {
  vector<Formal> formals;
  BlockPlan block;
  bool hasApply;
};
using Args = vector<pair<string, V>>;
struct Circuit {
  Class *cls;
  Scope *ports;
  set<string> used;
  map<string, int> serial;
  string prefix;
  vector<string> pending;
  string constructorPrefix = {};
  set<string> instances = {};
  string fresh(string base) {
    if (base.empty())
      base = "_T";
    ident(base);
    string s;
    do {
      s = numbered(base, serial[base]++);
    } while (!used.insert(s).second);
    return s;
  }

  // Chisel names Data after evaluating a val. The result might be a Seq
  // of nodes, some of which other operations have already used. Refer to
  // each anonymous node by a slot until all name suggestions are known.
  // NUL is not a valid character in a native identifier.
  string temporary() {
    auto slot = pending.size();
    pending.push_back(prefix.empty() ? "_T" : "_" + prefix + "_T");
    return string(1, '\0') + to_string(slot) + '\0';
  }
  void suggest(const V &result, size_t first, const string &name,
               bool tupleElement = false) {
    if (result.kind == V::List || result.kind == V::Option) {
      for (size_t j = 0; j < result.items.size(); ++j)
        suggest(result.items[j], first,
                result.kind == V::Option
                    ? name
                    : name + "_" + to_string(j + (result.name == "Tuple")),
                result.name == "Tuple");
    } else if ((result.kind == V::Signal || result.kind == V::Memory ||
                result.kind == V::Instance) &&
               result.name.starts_with('\0') &&
               result.name.find('\0', 1) == result.name.size() - 1) {
      auto slot = std::stoul(result.name.substr(1));
      if (slot >= first &&
          (tupleElement || result.kind == V::Instance ||
           pending.at(slot) == (prefix.empty() ? "_T" : "_" + prefix + "_T") ||
           pending.at(slot) == prefix + "_REG" ||
           pending.at(slot).starts_with(name + "_")))
        pending[slot] = name;
    }
  }
  void resolveNames(Program &program) {
    if (pending.empty())
      return;
    for (auto &base : pending)
      base = fresh(base);
    auto resolve = [&](string &line) {
      auto pos = line.find('\0');
      while (pos != string::npos) {
        auto end = line.find('\0', pos + 1);
        require(end != string::npos, "malformed Chisel name slot");
        auto &name =
            pending.at(std::stoul(line.substr(pos + 1, end - pos - 1)));
        line.replace(pos, end - pos + 1, name);
        pos = line.find('\0', pos + name.size());
      }
    };
    for (auto &line : cls->body)
      resolve(line);
    // dontTouch can capture a pending name from the same constructor.
    if (auto it = program.directives.find(cls->name);
        it != program.directives.end())
      for (auto &target : it->second.preserve)
        resolve(target);
  }
};

struct Interpreter {
  Program &program;
  explicit Interpreter(Program &p) : program(p) {}
  bool standalone = true;
  const Boundary *tileBoundary = nullptr;
  const Tree *tileTree = nullptr;
  const Boundary *icacheBoundary = nullptr;
  const CacheContext *cacheContext = nullptr;
  map<string, unsigned> cacheNames;
  string cacheCall(const string &fn, const vector<string> &args) {
    require(cacheContext, "missing TileLink context for " + fn);
    auto &c = module();
    auto begin = c.cls->body.size();
    for (const auto &[key, count] : c.serial)
      if (count > 0)
        cacheNames[key] = std::max(cacheNames[key], unsigned(count));
    auto value = linkedCacheCall(program, *c.cls, *cacheContext, cacheNames, fn,
                                 c.prefix, args);
    for (size_t k = begin; k < c.cls->body.size(); ++k) {
      auto &line = c.cls->body[k];
      if (line.starts_with("val ")) {
        auto name = line.substr(4, line.find(' ', 4) - 4);
        require(c.used.insert(name).second, "duplicate cache binding " + name);
      }
    }
    return value;
  }
  bool splitMemoryWrites = false;
  bool linkedConnections = false;
  const DiplomacyContext *diplomacy = nullptr;
  const map<string, vector<LinkedClass>> *families = nullptr;
  map<string, bool> edgeInputs;
  string rootName(const V &v) const {
    return v.name.substr(0, v.name.find_first_of(".["));
  }

  bool sourceNames = false;
  // A linked specialization owns its anonymous type names. Distinct
  // elaboration workers can allocate identical local ordinals.
  string recordPrefix;
  bool nestNames = false;
  set<string> rawModules;
  map<string, string> links, typeLinks;
  set<string> importedTraits, missingPaths;
  map<string, std::function<bool(const Args &)>> linkedArguments;
  std::function<void(const V &, const V &)> decoder;
  map<Scope *, map<string, Decl>> localClasses;
  Scope *localOwner(Scope *s, const string &name) const {
    if (!localClasses.empty())
      for (; s; s = s->outer)
        if (auto it = localClasses.find(s);
            it != localClasses.end() && it->second.contains(name))
          return s;
    return nullptr;
  }
  const Decl *product(Scope *s, const string &name) const {
    auto *owner = localOwner(s, name);
    const auto &table = owner ? localClasses.at(owner) : classes;
    auto d = table.find(name);
    return d != table.end() && d->second.product ? &d->second : nullptr;
  }
  bool implicitApply(Scope *s, const string &name) const {
    if (!product(s, name))
      return false;
    auto obj = objects.find(name);
    if (obj == objects.end() || localOwner(s, name))
      return true;
    const auto &d = obj->second;
    return d.plan ? !d.plan->hasApply : find(d.body, "apply") == d.body.size();
  }
  Decl parseDecl(Code code, const string &path);
  map<string, vector<int>> expectedArgs;
  map<string, string> aliases;
  std::function<void(Scope *)> beforeRoot;
  string clock = "clock", reset = "reset";
  using Initializers = vector<pair<const Decl *, vector<Code>>>;
  // Scala arrays are mutable references. Keep their elements outside
  // copied values so closures and aliases observe each update.
  std::deque<vector<V>> arrays;
  V array(vector<V> values) {
    V a(V::List, "Array");
    a.i = arrays.size();
    arrays.push_back(std::move(values));
    return a;
  }
  string sourceLabel;
  size_t labelFile = 0;
  set<string> mixed;
  bool sourceApplications = false;
  map<string, Scope *> bundleScopes;
  map<string, set<string>> optionalFields;
  // External constructors are explicitly registered with their linked ABI.
  // Only ports, never child implementations, are imported into Scala scope.
  void import(const map<string, string> &modules) {
    standalone = false;
    links = modules;
    LinkedTypes linked(program);
    for (auto &[type, _] : program.bundles) {
      auto &fields = layouts[type];
      string shape;
      for (auto &f : linked.fields(type)) {
        fields.emplace_back(f.name, data(f.type, f.flip));
        shape += (f.flip ? "flip " : "") + f.name + ": " + f.type + ";";
      }
      // MixedVec is encoded as a Record with descending decimal keys.
      // Restore static indexing when crossing a separately built child ABI.
      bool numbered = !fields.empty();
      for (size_t j = 0; numbered && j < fields.size(); ++j)
        numbered = fields[j].first == to_string(fields.size() - 1 - j);
      if (numbered)
        mixed.insert(type);
      interned.emplace(shape, type);
    }
    for (auto &[name, key] : modules) {
      auto *ports = scope(nullptr);
      for (auto &field : linked.ports(key)) {
        auto port = hw(field.name, field.type);
        port.flip = !field.flip;
        ports->fields.emplace_back(field.name, port);
        ports->vars.emplace(field.name, port);
      }
      if (!ports->vars.contains("clock") || !ports->vars.contains("reset"))
        rawModules.insert(key);
      childPorts[key] = ports;
    }
  }
  std::deque<Source> sources;
  std::deque<Scope> scopes;
  // Only artifact callers require exhaustively checked user bindings. Track
  // inherited parameters at their leaf, so tile.width cannot hide tile.wdith.
  bool strictInputs = false;
  map<pair<size_t, string>, string> unusedInputs;
  const V &readValue(Scope *s, const string &name) {
    if (strictInputs)
      unusedInputs.erase({s->id, name});
    return s->vars.at(name);
  }
  map<string, Decl> classes, objects;
  map<string, Scope *> objectValues;
  map<string, vector<pair<string, V>>> layouts;
  map<string, string> interned, cache;
  map<string, Scope *> childPorts;
  map<string, int> variants;
  set<string> building;
  Scope global;
  Circuit *circuit = nullptr;
  int depth = 0;
  size_t budget = 5000000;
  struct Depth {
    Interpreter &ctx;
    explicit Depth(Interpreter &ctx) : ctx(ctx) {
      require(++ctx.depth < 256 && ctx.budget--, "excessive Scala expansion");
    }
    ~Depth() { --ctx.depth; }
  };
  Scope *scope(Scope *parent) {
    require(scopes.size() < 500000, "too many nested scopes");
    auto &s = scopes.emplace_back();
    s.id = scopes.size();
    s.outer = parent;
    return &s;
  }
  Circuit &module() {
    require(circuit != nullptr, "hardware outside a module");
    return *circuit;
  }
  void emit(string s) {
    auto &body = module().cls->body;
    require(body.size() < 1000000, "excessive module size");
    body.push_back(std::move(s));
  }
  V define(const string &bind, const string &rhs, const string &t) {
    auto name = sourceNames && bind.empty() ? module().temporary()
                                            : module().fresh(bind);
    emit("val " + name + " = " + rhs);
    return hw(name, t);
  }
  V op(string name, vector<V> args, string t, vector<int> constants = {},
       string bind = {}) {
    string rhs = name + "(";
    for (size_t j = 0; j < args.size(); ++j)
      rhs += (j ? ", " : "") + args[j].ref();
    for (auto i : constants)
      rhs += ", " + to_string(i);
    return define(bind, rhs + ")", t);
  }
  int widthOf(const V &x) const {
    int w = parseType(x.type(), program.bundles).width;
    require(w > 0 && w <= 65536,
            "expected known nonzero width for " + x.name + " (" + x.ty + ")");
    return w;
  }
  bool inferred(const V &a) const { return a.ty == "S" || a.ty == "U"; }
  V slice(V a, int hi, int lo) {
    require(lo >= 0 && lo <= hi && hi < 65536 &&
                (inferred(a) || hi < widthOf(a)),
            "invalid slice of " + a.name + " (" + a.ty + ")");
    if (sourceNames && a.uintLiteral && hi < 63)
      return lit((uint64_t(a.i) >> lo) & ((uint64_t(1) << (hi - lo + 1)) - 1),
                 hi - lo + 1);
    return op("bits", {a}, bits(hi - lo + 1), {hi, lo});
  }
  V joinBits(V hi, V lo, string bind = {}) {
    return op("cat", {hi, lo},
              inferred(hi) || inferred(lo) ? "U"
                                           : bits(widthOf(hi) + widthOf(lo)),
              {}, bind);
  }
  V pack(std::span<const V> xs, string bind = {}) {
    require(!xs.empty(), "empty Cat");
    if (xs.size() == 1)
      return xs[0];
    size_t cut = (xs.size() + 1) / 2;
    if (sourceNames) {
      auto name = bind.empty() ? module().prefix : bind;
      if (!name.empty())
        name += "_";
      auto lo = pack(xs.subspan(cut), name + "lo");
      auto hi = pack(xs.first(cut), name + "hi");
      return joinBits(hi, lo, bind);
    }
    auto hi = pack(xs.first(cut));
    auto lo = pack(xs.subspan(cut));
    return joinBits(hi, lo);
  }
  V mux(V cond, V a, V b) {
    require(widthOf(cond) == 1, "expected Bool selector");
    auto type = a.ty;
    if (a.ty != b.ty) {
      require((a.ty.starts_with("U") && b.ty.starts_with("U")) ||
                  (a.ty.starts_with("S") && b.ty.starts_with("S")),
              "Mux type mismatch " + a.ty + " and " + b.ty);
      type = type.substr(0, 1) +
             (inferred(a) || inferred(b)
                  ? ""
                  : to_string(std::max(widthOf(a), widthOf(b))));
    }
    return op("mux", {cond, a, b}, type);
  }
  V recordType(const vector<pair<string, V>> &fields, Scope *source = nullptr);
  V select(V x, const string &key);
  vector<V> items(V x);
  V subscript(V x, vector<V> args);
  V asUInt(V v);
  void connect(V dst, V src, bool bulk = false, bool lane = false);
  V binary(string key, V a, V b);
  V primitive(string id, vector<V> args, string bind);
  void read(const fs::path &path);
  void inputs(const map<string, int> &args,
              const map<string, vector<int64_t>> &sequences = {});
  void bind(Scope *s, Code params, Args args, bool top = false,
            const ConstructorPlan *plan = nullptr);
  V instantiate(string name, Args args, bool root = false);
  V construct(string name, Args args, Scope *local = nullptr);
  void init(const Decl &d, Scope *s, Args args, set<string> &seen,
            bool root = false, Initializers *parents = nullptr);
  void pattern(Scope *s, Code pat, V v);
  V lookup(Scope *s, string key);
  V call(V fn, Args args);
  V evaluate(Scope *s, Code c, string bind = "");
  V named(Scope *s, Code c, string prefix, bool assign = false) {
    auto bind = assign ? "" : prefix;
    if (!sourceNames || !circuit)
      return evaluate(s, c, bind);
    if (assign) {
      for (auto &ch : prefix)
        if (ch == '.' || ch == '[')
          ch = '_';
      std::erase(prefix, ']');
      if ((nestNames || cacheContext) && prefix.starts_with('\0')) {
        auto end = prefix.find('\0', 1);
        prefix.replace(
            0, end + 1,
            module().pending.at(std::stoul(prefix.substr(1, end - 1))));
      }
      if (prefix.find('\0') != string::npos)
        prefix.clear();
    }
    auto &m = module();
    // A Module created inside an apply method inherits the lexical target.
    if (!assign && diplomacy && !m.prefix.empty() && !c.empty() &&
        c.front().text == "Module")
      bind = m.prefix + "_" + bind;
    else if ((nestNames || (linkedConnections && !sourceApplications &&
                            m.constructorPrefix.empty())) &&
             !m.prefix.empty() && !assign) {
      bind = prefix = m.prefix + "_" + prefix;
    }
    auto first = m.pending.size();
    std::swap(m.prefix, prefix);
    auto value = evaluate(s, c, bind);
    if (!assign) {
      m.suggest(value, first, bind);
      if (nestNames && value.kind == V::Signal &&
          value.name.starts_with('\0') &&
          value.name.find('\0', 1) == value.name.size() - 1) {
        auto slot = std::stoul(value.name.substr(1));
        if (slot >= first && m.pending.at(slot).starts_with(bind + "_"))
          m.pending.at(slot) = bind;
      }
    }
    std::swap(m.prefix, prefix);
    return value;
  }
  V block(Scope *s, Code c, const Decl *owner = nullptr,
          Initializers *defer = nullptr);
  BlockPlan prepareBlock(Code c, const Decl *owner);
  V statements(Scope *s, const vector<Code> &work);
  V statement(Scope *s, Code c);
  Args arguments(Scope *s, Code c);
  V collection(Scope *s, V x, string key, Reader &r);
  V lambda(Scope *s, Code c);
  V build(const string &name, Args args, string bind);
};

V Interpreter::recordType(const vector<pair<string, V>> &fields,
                          Scope *source) {
  vector<string> decl;
  string key;
  // Identical layouts may have methods that capture different arguments.
  // Keep the lexical environment with the type even through Vec and Input.
  bool methods =
      source && std::any_of(source->vars.begin(), source->vars.end(),
                            [&](const auto &entry) {
                              return entry.second.kind == V::Function ||
                                     (nestNames && entry.second.kind == V::Int);
                            });
  if (methods)
    key = "@scope:" + to_string(source->id) + ";";
  vector<pair<string, V>> actual;
  set<string> optional;
  for (auto &[name, value] : fields) {
    if (value.kind == V::Option) {
      key += "optional(" + name + ");";
      optional.insert(name);
      if (value.items.empty())
        continue;
      require(value.items.size() == 1, "invalid optional bundle field");
    }
    const auto &x = value.kind == V::Option ? value.items.front() : value;
    auto line =
        (x.flip ? "flip " : "") + program_detail::name(name) + ": " + x.type();
    decl.push_back(line);
    key += line + ";";
    actual.emplace_back(name, x);
  }
  if (!interned.contains(key)) {
    auto id = recordPrefix + "Record" + to_string(layouts.size());
    while (layouts.contains(id))
      id += "_";
    record(program, id, decl);
    layouts[id] = std::move(actual);
    interned[key] = id;
    if (methods)
      bundleScopes[id] = source;
    if (!optional.empty())
      optionalFields[id] = std::move(optional);
  }
  return data(interned.at(key));
}

V Interpreter::select(V x, const string &key) {
  if (x.kind == V::Object || x.kind == V::Instance) {
    require(x.env && x.env->vars.contains(key),
            "unknown member " + x.name + "." + key);
    auto m = readValue(x.env, key);
    if (x.kind == V::Instance && m.kind == V::Signal) {
      m.name = x.name + "." + key;
      m.flip = !m.flip;
    }
    return m;
  }
  if (diplomacy) {
    auto it = diplomacy->zeroDefaults.find(x.name + "." + key);
    if (it != diplomacy->zeroDefaults.end()) {
      // Each read of a missing Record method executes its fallback. Model
      // WireDefault(0.U.asTypeOf(...)) using the actual nested channel ABI.
      const auto &type = it->second;
      auto value = define("_WIRE", "Wire(" + type + ")", type);
      auto clear = [&](auto &self, const V &dst) -> void {
        if (layouts.contains(dst.ty)) {
          const auto &members = layouts.at(dst.ty);
          for (auto f = members.rbegin(); f != members.rend(); ++f)
            self(self, select(dst, f->first));
        } else if (vectorType(dst.ty)) {
          for (auto &item : items(dst))
            self(self, item);
        } else {
          require(dst.ty.starts_with("U"),
                  "expected UInt in default aggregate");
          connect(dst, lit(0, widthOf(dst)));
        }
      };
      clear(clear, value);
      auto wire = define("_WIRE", "Wire(" + type + ")", type);
      for (auto f = layouts.at(type).rbegin(); f != layouts.at(type).rend();
           ++f)
        emit(wire.name + "." + f->first + " := " + value.name + "." + f->first);
      return wire;
    }
  }
  if (missingPaths.contains(x.name + "." + key))
    return V(V::Option);
  require(layouts.contains(x.ty),
          "expected Bundle member " + x.name + "." + key);
  for (auto &[name, v] : layouts.at(x.ty))
    if (name == key) {
      if (x.kind == V::Data)
        return data(v.ty, x.flip != v.flip);
      auto child = hw(x.ref() + "." + key, v.ty);
      child.flip = x.flip != v.flip;
      return child;
    }
  if (bundleScopes.contains(x.ty)) {
    auto *source = bundleScopes.at(x.ty);
    require(source->vars.contains(key),
            "missing Bundle member " + key + " in " + x.name);
    auto *env = scope(source->outer);
    env->vars = source->vars;
    for (auto &[name, _] : layouts.at(x.ty))
      env->vars[name] = select(x, name);
    for (auto &[_, v] : env->vars)
      if (v.kind == V::Function && v.env == source)
        v.env = env;
    return env->vars.at(key);
  }
  if (icacheBoundary && x.ty == "TLBundleA" && (key == "user" || key == "echo"))
    return V(V::Unit, "emptyMetadata");
  reject("missing Bundle member " + key + " in " + x.name);
}

vector<V> Interpreter::items(V x) {
  if (x.kind == V::List && (x.name == "Array" || x.name == "InputSeq"))
    return arrays.at(x.i);
  if (x.kind == V::List || x.kind == V::Option)
    return x.items;
  vector<V> result;
  if (mixed.contains(x.ty)) {
    for (size_t j = 0; j < layouts.at(x.ty).size(); ++j)
      result.push_back(select(x, to_string(j)));
  } else if (vectorType(x.ty)) {
    for (int i = 0; i < length(x.ty); ++i) {
      auto v = hw(index(x.ref(), i), element(x.ty));
      v.flip = x.flip;
      result.push_back(v);
    }
  } else {
    auto w = widthOf(x);
    for (int j = 0; j < w; ++j)
      result.push_back(slice(x, j, j));
  }
  return result;
}

V Interpreter::subscript(V x, vector<V> args) {
  require(args.size() == 1 || args.size() == 2, "wrong index count");
  if (args.size() == 2)
    return slice(x, args[0].count(), args[1].count());
  auto i = args[0];
  if (mixed.contains(x.ty))
    return select(x, to_string(i.count()));
  if (x.kind == V::List) {
    const auto &xs =
        x.name == "Array" || x.name == "InputSeq" ? arrays.at(x.i) : x.items;
    if (i.kind == V::Int) {
      require(size_t(i.count()) < xs.size(), "collection index out of range");
      return xs.at(i.count());
    }
    require(!xs.empty(), "empty hardware selection");
    if (nestNames) {
      V acc = xs.front();
      for (size_t j = 1; j < std::bit_ceil(xs.size()); ++j) {
        auto idx = j;
        // Chisel fills incomplete power-of-two subtrees by repeating
        // the last populated subtree of equal size.
        while (idx >= xs.size())
          idx ^= std::bit_floor(idx ^ (xs.size() - 1));
        acc = mux(binary("===", i, lit(j)), xs[idx], acc);
      }
      return acc;
    }
    V acc = xs.back();
    for (int j = int(xs.size()) - 2; j >= 0; --j)
      acc = mux(binary("===", i, lit(j)), xs[j], acc);
    return acc;
  }
  if (x.kind != V::Memory && vectorType(x.ty)) {
    auto n = length(x.ty);
    require(n > 0, "empty Vec index");
    string idx;
    if (i.kind == V::Int) {
      require(i.count() < n, "Vec index out of range");
      idx = to_string(i.i);
    } else {
      if (n == 1)
        idx = "0";
      else {
        if (inferred(i))
          i = slice(binary("|", i, lit(0, width(n))), width(n) - 1, 0);
        else if (widthOf(i) > width(n))
          i = slice(i, width(n) - 1, 0);
        idx = i.ref();
      }
    }
    auto v = hw(x.ref() + "[" + idx + "]", element(x.ty));
    v.flip = x.flip;
    return v;
  }
  if (x.kind == V::Memory) {
    require(!clock.empty(), "memory port needs a clock");
    if (i.kind == V::Int)
      i = lit(i.count());
    auto prefix =
        sourceNames && !module().prefix.empty() ? module().prefix + "_" : "";
    if (x.i == 1) {
      i = lit(0);
      if (sourceNames) {
        auto wire = define("_" + prefix + "WIRE", "Wire(U)", "U");
        connect(wire, i);
        i = wire;
      }
    } else if (inferred(i)) {
      auto w = width(x.i);
      i = slice(binary("|", i, lit(0, w)), w - 1, 0);
    } else if (widthOf(i) > width(x.i))
      i = slice(i, width(x.i) - 1, 0);
    auto port = define(
        sourceNames ? prefix + "MPORT" : "read",
        "memPort(" + x.name + ", infer, " + i.ref() + ", " + clock + ")", x.ty);
    port.memoryPort = linkedConnections;
    return port;
  }
  if (i.kind == V::Int)
    return slice(x, i.count(), i.count());
  return slice(binary(">>", x, i), 0, 0);
}
V Interpreter::asUInt(V x) {
  if (x.kind == V::Int) {
    require(x.host() >= 0, "negative UInt literal");
    return lit(x.host());
  }
  if (x.ty.starts_with("U"))
    return x;
  if (vectorType(x.ty) || x.kind == V::List) {
    auto xs = items(x);
    std::reverse(xs.begin(), xs.end());
    for (auto &v : xs)
      v = asUInt(v);
    return pack(xs);
  }
  if (layouts.contains(x.ty)) {
    vector<V> fields;
    for (auto &[key, _] : layouts.at(x.ty))
      fields.push_back(asUInt(select(x, key)));
    return pack(fields);
  }
  if (sourceNames && x.sintLiteral && widthOf(x) < 63) {
    auto n = widthOf(x);
    return lit(x.i & ((int64_t{1} << n) - 1), n);
  }
  return op("asUInt", {x}, inferred(x) ? "U" : bits(widthOf(x)));
}
void Interpreter::connect(V dst, V src, bool bulk, bool lane) {
  if (dst.kind == V::Unit && dst.name == "emptyMetadata" &&
      src.name == "DontCare")
    return;
  // Structural payloads write their immediate fields, including each
  // record of a Vec. Equivalent passive library types can connect as a unit.
  if (dst.memoryPort && src.kind == V::Signal && layouts.contains(dst.ty) &&
      layouts.contains(src.ty) &&
      program.bundles.at(dst.ty).encoded ==
          program.bundles.at(src.ty).encoded) {
    string previous;
    auto &leaves = program.bundles.at(dst.ty).leaves;
    for (auto &[path, flip] : leaves) {
      require(!flip, "expected passive memory payload");
      if (!splitMemoryWrites)
        continue;
      auto end = path.find_first_of(".[", 1);
      if (end != string::npos && path[end] == '[') {
        auto next = path.find("].", end);
        if (next != string::npos)
          end = path.find_first_of(".[", next + 2);
      }
      auto field = path.substr(0, end);
      if (field != previous)
        emit(dst.ref() + field + " := " + src.ref() + field);
      previous = field;
    }
    if (!splitMemoryWrites)
      emit(dst.ref() + " := " + src.ref());
    return;
  }
  if (sourceNames && linkedConnections && (!bulk || sourceApplications) &&
      !dst.flip && src.kind == V::Signal && vectorType(dst.ty) &&
      dst.ty == src.ty &&
      module().ports->vars.contains(
          dst.name.substr(0, dst.name.find_first_of(".[")))) {
    emit(dst.ref() + " := " + src.ref());
    return;
  }
  if (vectorType(dst.ty)) {
    auto sinks = items(dst);
    if (src.kind == V::Unit) {
      for (auto d : sinks)
        connect(d, src, bulk);
      return;
    }
    auto sources = items(src);
    require(sinks.size() == sources.size(), "Vec connect size mismatch");
    for (size_t i = 0; i < sinks.size(); ++i)
      connect(sinks[i], sources[i], bulk, true);
    return;
  }
  if (layouts.contains(dst.ty)) {
    if (src.kind != V::Unit) {
      require(layouts.contains(src.ty),
              "expected Bundle source for " + dst.name);
      if (bulk)
        require(layouts.at(dst.ty).size() == layouts.at(src.ty).size(),
                "bulk connect shape mismatch");
    }
    auto &fields = layouts.at(dst.ty);
    if (sourceApplications && src.kind == V::Signal && src.ty == dst.ty &&
        lane) {
      if (bulk && dst.flip)
        std::swap(dst, src);
      if (bulk)
        emit(dst.ref() + " := " + src.ref());
      else
        emit("connect(" + dst.ty + ", " + dst.ref() + ", " + src.ref() + ")");
      return;
    }
    // Chisel can preserve a passive aggregate when a linked child drives a
    // matching output. Other connections visit Bundle fields in elements
    // order (reverse declaration order) and Vec lanes in ascending order.
    // Preserve passive payload assignments on negotiated wires. Connections
    // between two edge wires may also retain the flipped handshake as one
    // bidirectional aggregate. A child port still needs a reversed ready path.
    if (bulk && diplomacy && edgeInputs.contains(rootName(dst))) {
      if (src.kind == V::Signal && !dst.flip) {
        const auto &target = program.bundles.at(dst.ty);
        const bool passive =
            std::none_of(target.leaves.begin(), target.leaves.end(),
                         [](const auto &pair) { return pair.second; });
        if (target.encoded == program.bundles.at(src.ty).encoded &&
            (passive || (src.flip && edgeInputs.contains(rootName(src))))) {
          emit(dst.ref() + " := " + src.ref());
          return;
        }
      }
    } else if (linkedConnections && src.kind == V::Signal && !dst.flip &&
               (nestNames || dst.name.starts_with('\0') ||
                module().ports->vars.contains(
                    dst.name.substr(0, dst.name.find_first_of(".["))))) {
      auto &target = program.bundles.at(dst.ty);
      if (target.encoded == program.bundles.at(src.ty).encoded &&
          ((!bulk &&
            std::none_of(target.leaves.begin(), target.leaves.end(),
                         [](const auto &pair) { return pair.second; })) ||
           (bulk && src.flip && !sourceApplications))) {
        if (nestNames &&
            module().instances.contains(dst.name.substr(0, dst.name.find('.'))))
          emit("connect(" + dst.ty + ", " + dst.ref() + ", " + src.ref() + ")");
        else
          emit(dst.ref() + " := " + src.ref());
        return;
      }
    }
    for (size_t j = 0; j < fields.size(); ++j) {
      auto &key = fields[linkedConnections ? fields.size() - j - 1 : j].first;
      auto lhs = select(dst, key);
      auto rhs = src.kind == V::Unit ? src : select(src, key);
      connect(lhs, rhs, bulk);
    }
    return;
  }
  if (bulk && dst.flip)
    std::swap(dst, src);
  if (src.kind == V::Unit)
    require(src.name == "DontCare", "missing hardware value");
  else
    require(!layouts.contains(src.ty) && !vectorType(src.ty),
            "expected scalar source for " + dst.name);
  emit(dst.ref() + " := " + (src.kind == V::Unit ? src.name : src.ref()));
}

V Interpreter::binary(string k, V a, V b) {
  if (k == "->")
    return list({a, b});
  if ((k == "==" || k == "!=") && a.kind == V::Object && b.kind == V::Object) {
    bool equal = a.env == b.env;
    auto *d = a.env ? product(a.env->outer, a.name) : nullptr;
    if (!equal && d && b.env && a.name == b.name &&
        d == product(b.env->outer, b.name)) {
      equal = true;
      for (auto field : split(d->constructor)) {
        auto key = field.front().text;
        equal &= binary("==", a.env->vars.at(key), b.env->vars.at(key)).truth();
      }
    }
    return int(k == "==" ? equal : !equal);
  }
  if (k == "contains") {
    for (auto &x : items(a))
      if (binary("==", x, b).truth())
        return 1;
    return 0;
  }
  if ((k == "|" || k == "&" || k == "^") &&
      (vectorType(a.ty) || a.kind == V::List)) {
    auto xs = items(a), ys = items(b);
    require(xs.size() == ys.size(), "elementwise width mismatch");
    for (size_t j = 0; j < xs.size(); ++j)
      xs[j] = binary(k, xs[j], ys[j]);
    return list(std::move(xs));
  }
  if ((k == "==" || k == "!=") && a.kind == V::Option && b.kind == V::Option) {
    bool equal = a.items.size() == b.items.size();
    if (equal && !a.items.empty())
      equal = binary("==", a.items.front(), b.items.front()).truth();
    return int(k == "==" ? equal : !equal);
  }
  if (k == "+" && a.kind == V::Text && b.kind == V::Text)
    return V(V::Text, a.name + b.name);
  if (k == ":+") {
    auto xs = items(a);
    xs.push_back(b);
    return list(std::move(xs));
  }
  if (a.kind == V::Pattern || b.kind == V::Pattern) {
    if (a.kind == V::Pattern)
      std::swap(a, b);
    require((k == "===" || k == "=/=") && a.ty.starts_with("U"),
            "invalid BitPat comparison");
    return binary(k, binary("&", a, lit(std::stoll(b.ty))), lit(b.i));
  }
  if (k == "++" || k == "+:") {
    if (k == "++" && a.kind == V::List && a.name == "Map" &&
        b.kind == V::List && b.name == "Map") {
      a.items.insert(a.items.end(), b.items.begin(), b.items.end());
      return primitive("Map", std::move(a.items), "");
    }
    auto xs = k == "++" ? items(a) : vector<V>{a};
    auto ys = items(b);
    require(xs.size() + ys.size() <= 65536, "collection too large");
    xs.insert(xs.end(), ys.begin(), ys.end());
    return list(std::move(xs));
  }
  if (k == "zip") {
    auto xs = items(a), ys = items(b);
    vector<V> out;
    for (size_t j = 0; j < std::min(xs.size(), ys.size()); ++j)
      out.push_back(list({xs[j], ys[j]}));
    return list(std::move(out));
  }
  if (a.kind == V::Real || b.kind == V::Real) {
    auto x = numeric(a), y = numeric(b);
    if (k == "+")
      return real(x + y);
    if (k == "-")
      return real(x - y);
    if (k == "*")
      return real(x * y);
    if (k == "/")
      return real(x / y);
    reject("unsupported real arithmetic " + k);
  }
  if (a.kind == V::Wide || b.kind == V::Wide) {
    auto widen = [](const V &x) -> __int128 {
      return x.kind == V::Wide ? __int128(std::stoull(x.name)) : x.host();
    };
    auto x = widen(a), y = widen(b);
    __int128 z;
    if (k == "+")
      z = x + y;
    else if (k == "-")
      z = x - y;
    else
      reject("unsupported wide BigInt operation " + k);
    require(z >= 0 && z <= UINT64_MAX, "BigInt outside supported range");
    return V(V::Wide, to_string(uint64_t(z)));
  }
  if (a.kind == V::Int && b.kind == V::Int) {
    int64_t x = a.i, y = b.i;
    auto safe = [](__int128 value) {
      require(value >= INT64_MIN && value <= INT64_MAX,
              "host arithmetic overflow");
      return int64_t(value);
    };
    if (k == "+")
      return safe(__int128(x) + y);
    if (k == "-")
      return safe(__int128(x) - y);
    if (k == "*")
      return safe(__int128(x) * y);
    if (k == "/" || k == "%") {
      require(y && !(x == INT64_MIN && y == -1), "invalid integer division");
      return k == "/" ? x / y : x % y;
    }
    if (k == "<<") {
      auto z = __int128(x) * (__int128(1) << b.count(63));
      if (a.name == "BigInt" && z > INT64_MAX && z <= UINT64_MAX)
        return V(V::Wide, to_string(uint64_t(z)));
      return safe(z);
    }
    if (k == ">>")
      return x >> b.count(62);
    if (k == "&")
      return x & y;
    if (k == "|")
      return x | y;
    if (k == "^")
      return x ^ y;
    if (k == "max")
      return std::max(x, y);
    if (k == "min")
      return std::min(x, y);
    if (k == "==")
      return x == y;
    if (k == "!=")
      return x != y;
    if (k == "<")
      return x < y;
    if (k == "<=")
      return x <= y;
    if (k == ">")
      return x > y;
    if (k == ">=")
      return x >= y;
    if (k == "||")
      return a.truth() || b.truth();
    if (k == "&&")
      return a.truth() && b.truth();
    reject("unknown Scala operator " + k);
  }
  if (k == "##" && a.kind == V::Option)
    return a.items.empty() ? b : joinBits(asUInt(a.items[0]), asUInt(b));
  if (k == "##")
    return joinBits(asUInt(a), asUInt(b));
  if (k == "<<" || k == ">>") {
    bool left = k == "<<";
    if ((a.ty == "U" || a.ty == "S") && b.kind == V::Int)
      return op(left ? "shl" : "shr", {a}, a.ty, {b.count()});
    if (inferred(a)) {
      require(!left || widthOf(b) <= 15, "excessive dynamic shift");
      return op(left ? "dshl" : "dshr", {a, b}, a.ty);
    }
    auto w = widthOf(a);
    if (b.kind == V::Int) {
      int n = b.count();
      auto t = a.ty.substr(0, 1) + to_string(left ? w + n : std::max(1, w - n));
      if (!left && n >= w && a.ty.starts_with("U"))
        return lit(0);
      return op(left ? "shl" : "shr", {a}, t, {n});
    }
    if (left)
      require(widthOf(b) <= 15, "excessive dynamic left shift");
    return op(left ? "dshl" : "dshr", {a, b},
              left ? bits(w + (1 << widthOf(b)) - 1) : a.ty);
  }
  static const map<string, string> comparisons = {
      {"===", "eq"}, {"=/=", "neq"}, {">=", "geq"}, {">==", "geq"},
      {"<=", "leq"}, {">", "gt"},    {"<", "lt"}};
  if (k == ">==") {
    auto g = binary(">=", a, b);
    return binary("||", g, binary("===", b, lit(0)));
  }
  if (comparisons.contains(k))
    return op(comparisons.at(k), {a, b}, "U1");
  if (inferred(a) || inferred(b)) {
    require((k == "|" || k == "&" || k == "+" || k == "-" || k == "^") &&
                a.ty[0] == b.ty[0],
            "unsupported inferred-width operand " + k);
    auto result = op(k == "|"   ? "or"
                     : k == "&" ? "and"
                     : k == "^" ? "xor"
                     : k == "+" ? "add"
                                : "sub",
                     {a, b}, "U");
    if (k == "+" || k == "-")
      result = op("tail", {result}, "U", {1});
    return a.ty == "S" || b.ty == "S" ? op("asSInt", {result}, "S") : result;
  }
  auto wa = widthOf(a), wb = widthOf(b);
  int w = std::max(wa, wb);
  if (k == "&&" || k == "||")
    require(w == 1, "Boolean operator on non-Bool");
  bool sign = a.ty.starts_with("S") && b.ty.starts_with("S");
  auto t = [&](int n) { return (sign ? "S" : "U") + to_string(n); };
  if (k == "*" || k == "/" || k == "%")
    return op(k == "*"   ? "mul"
              : k == "/" ? "div"
                         : "rem",
              {a, b},
              t(k == "*"   ? wa + wb
                : k == "/" ? wa + sign
                           : std::min(wa, wb)));
  if (k == "+" || k == "-" || k == "+&" || k == "-&" || k == "+%" ||
      k == "-%") {
    auto sum = op(k[0] == '+' ? "add" : "sub", {a, b}, t(w + 1));
    if (k.ends_with("&"))
      return sum;
    auto truncated = op("tail", {sum}, bits(w), {1});
    return sign ? op("asSInt", {truncated}, t(w)) : truncated;
  }
  if (k == "&" || k == "&&" || k == "|" || k == "||" || k == "^") {
    auto z = op(k[0] == '&'   ? "and"
                : k[0] == '|' ? "or"
                              : "xor",
                {a, b}, bits(w));
    return sign ? op("asSInt", {z}, t(w)) : z;
  }
  reject("unsupported hardware operator " + k);
}

V Interpreter::primitive(string id, vector<V> args, string bind) {
  auto arg = [&](size_t n) -> V {
    require(args.size() == n, "wrong argument count for " + id);
    return n ? args[0] : V{};
  };
  if (id == "Array")
    return array(std::move(args));
  if (id == "IndexedSeq" || id == "Seq" || id == "List" || id == "Vector")
    return list(std::move(args));
  if (id == "Set" || id == "Map") {
    V result(V::List, id);
    map<int64_t, size_t> indices;
    for (auto &entry : args) {
      require(id == "Set" || (entry.kind == V::List && entry.items.size() == 2),
              "expected a key/value pair");
      auto key = (id == "Set" ? entry : entry.items[0]).host();
      auto [it, added] = indices.emplace(key, result.items.size());
      if (added)
        result.items.push_back(std::move(entry));
      else
        result.items[it->second] = std::move(entry);
    }
    return result;
  }
  if (id == "Some" || id == "Option") {
    V opt(V::Option);
    auto value = arg(1);
    if (id == "Some" || value.name != "null")
      opt.items = {value};
    return opt;
  }
  if (id == "log2Ceil" || id == "log2Up" || id == "log2Floor") {
    auto n = arg(1).count();
    require(n > 0, "nonpositive log2");
    return id == "log2Floor" ? int(std::bit_width(unsigned(n)) - 1)
                             : std::max(int(id == "log2Up"), width(n));
  }
  if (id == "ArrayBuffer") {
    auto v = list(std::move(args));
    v.name = id;
    return v;
  }
  if (id == "isPow2")
    return int(std::has_single_bit(unsigned(arg(1).count())));
  if (id == "BigInt") {
    V n(arg(1).host());
    n.name = "BigInt";
    return n;
  }
  if (id == "BitPat") {
    auto x = arg(1);
    require(x.kind == V::Text && x.name.starts_with("b") && x.name.size() > 1 &&
                x.name.size() <= 64,
            "invalid BitPat");
    V out(V::Pattern, x.name.substr(1));
    int64_t mask = 0;
    for (char c : out.name) {
      require(c == '0' || c == '1' || c == '?', "invalid BitPat digit");
      mask = mask * 2 + (c != '?');
      out.i = out.i * 2 + (c == '1');
    }
    out.ty = to_string(mask);
    return out;
  }
  if (id == "UInt" || id == "Bits" || id == "SInt") {
    string t = id == "SInt" ? "S" : "U";
    if (!args.empty())
      t += to_string(arg(1).count());
    return data(t);
  }
  if (id == "Bool" || id == "Clock" || id == "Reset" || id == "AsyncReset") {
    arg(0);
    return data(id == "Bool" ? "U1" : id);
  }
  if (id == "Input" || id == "Output" || id == "Flipped" ||
      id == "chiselTypeOf") {
    auto t = arg(1).asType();
    // Input and Output recursively coerce directions. Flipped only reverses
    // the aggregate's orientation and retains all internal relative flips.
    if (id == "Input" || id == "Output") {
      auto passive = [&](auto &self, const string &ty) -> string {
        if (vectorType(ty))
          return vecType(length(ty), self(self, element(ty)));
        if (!layouts.contains(ty))
          return ty;
        vector<pair<string, V>> fields;
        bool changed = false;
        for (auto &[field, x] : layouts.at(ty)) {
          auto t = self(self, x.ty);
          changed |= x.flip || t != x.ty;
          fields.emplace_back(field, data(t));
        }
        if (!changed)
          return ty;
        auto type =
            recordType(fields, bundleScopes.contains(ty) ? bundleScopes.at(ty)
                                                         : nullptr)
                .ty;
        if (mixed.contains(ty))
          mixed.insert(type);
        return type;
      };
      t.ty = passive(passive, t.ty);
    }
    t.flip = id == "Flipped" ? !t.flip : id == "Input";
    return t;
  }
  if (id == "MixedVec") {
    auto values = items(arg(1));
    vector<pair<string, V>> fields;
    for (size_t j = values.size(); j-- > 0;)
      fields.emplace_back(to_string(j), values[j].asType());
    auto t = recordType(fields);
    mixed.insert(t.ty);
    return t;
  }
  if (id == "Vec") {
    int n = arg(2).count();
    return data(vecType(n, args[1].type()), args[1].flip);
  }
  if (id == "Valid" || id == "ValidIO" || id == "Decoupled" ||
      id == "DecoupledIO" || id == "Irrevocable") {
    vector<pair<string, V>> fields;
    if (!id.starts_with("Valid"))
      fields.push_back({"ready", data("U1", true)});
    fields.push_back({"valid", data("U1")});
    fields.push_back({"bits", arg(1).asType()});
    return recordType(fields);
  }
  if (id == "IO") {
    auto v = arg(1);
    require(v.kind == V::Data && !bind.empty(), "IO must bind a Chisel type");
    auto &c = module();
    auto name = c.fresh(bind);
    auto port = hw(name, v.ty);
    port.flip = v.flip;
    c.ports->vars.emplace(name, port);
    c.ports->fields.emplace_back(name, port);
    return port;
  }
  if (id == "requireIsChiselType") {
    require(arg(1).kind == V::Data, "expected an unbound Chisel type");
    return {};
  }
  if (id == "Mem" || id == "SyncReadMem") {
    int n = arg(2).count();
    require(n > 0, "empty memory");
    auto x = define(bind, id + "(" + to_string(n) + ", " + args[1].type() + ")",
                    args[1].ty);
    x.i = n;
    x.kind = V::Memory;
    return x;
  }
  if (id == "LFSR" && links.contains("MaxPeriodFibonacciLFSR")) {
    auto width = arg(2).count();
    auto gen = build("MaxPeriodFibonacciLFSR", {{"", width}},
                     module().prefix + "_prng");
    auto io = select(gen, "io"), seed = select(io, "seed");
    connect(select(seed, "valid"), lit(0));
    connect(select(seed, "bits"), V(V::Unit, "DontCare"));
    connect(select(io, "increment"), args[1]);
    return asUInt(select(io, "out"));
  }
  if (id == "Pipe" && args.size() == 3) {
    auto valid = args[0], payload = args[1];
    auto name = module().prefix;
    for (int j = 0; j < args[2].count(); ++j) {
      name += "_pipe";
      auto en = valid;
      valid = primitive("RegNext", {en, lit(0)}, name + "_v");
      payload = primitive("RegEnable", {payload, en}, name + "_b");
    }
    auto out = primitive("Wire", {primitive("Valid", {payload.asType()}, "")},
                         name + "_out");
    connect(select(out, "valid"), valid);
    connect(select(out, "bits"), payload);
    return out;
  }
  if (id == "Pipe") {
    auto x = arg(1);
    auto valid = select(x, "valid"), payload = select(x, "bits");
    if (sourceNames && !bind.empty()) {
      auto v = primitive("RegNext", {valid, lit(0)}, bind + "_pipe_v");
      auto b = primitive("RegEnable", {payload, valid}, bind + "_pipe_b");
      auto out = primitive("Wire", {x.asType()}, bind);
      connect(select(out, "valid"), v);
      connect(select(out, "bits"), b);
      return out;
    }
    auto out = primitive("Wire", {x.asType()}, bind);
    connect(select(out, "valid"), primitive("RegNext", {valid, lit(0)}, ""));
    connect(select(out, "bits"), primitive("RegEnable", {payload, valid}, ""));
    return out;
  }
  if (id == "Reg" || id == "RegNext" || id == "RegInit" || id == "RegEnable" ||
      id == "Wire" || id == "WireDefault" || id == "WireInit") {
    bool wire = id.starts_with("Wire"), next = id == "RegNext",
         enable = id == "RegEnable";
    bool reset = id == "RegInit" || (next && args.size() == 2) ||
                 (enable && args.size() == 3);
    require(!args.empty() && args.size() <= (enable ? 3u : 2u) &&
                (!enable || args.size() >= 2),
            "invalid register or wire arguments");
    if (id == "Reg" || id == "Wire")
      arg(1);
    auto t = args.front().type();
    // A literal with no .W supplies the reset value, not a type constraint.
    if (args.size() == 1 && args.front().unforcedLiteral &&
        (id == "RegInit" || id == "WireDefault" || id == "WireInit"))
      t.resize(1);
    auto name = bind.empty() ? (wire ? "_wire" : "_reg") : bind;
    if (nestNames && bind.empty() && id == "RegInit" &&
        !module().prefix.empty())
      name = module().prefix;
    if (sourceNames && bind.empty() && enable)
      name =
          (nestNames && !module().prefix.empty() ? module().prefix + "_" : "") +
          string("r"); // RegEnable.apply declares val r = Reg(...).
    if (sourceNames && next && !reset &&
        (t.starts_with("U") || t.starts_with("S")) &&
        (t.size() == 1 || std::isdigit(static_cast<unsigned char>(t[1])))) {
      // A Bool remains a one-bit Bool across an uninitialized RegNext.
      if (t != "U1")
        t.resize(1);
      if (bind.empty())
        name = (module().prefix.empty() ? "" : module().prefix + "_") + "REG";
    }
    if (nestNames && bind.empty() && next && !reset && !module().prefix.empty())
      name = module().prefix + "_REG";
    auto &constructorPrefix = module().constructorPrefix;
    if (!constructorPrefix.empty())
      name = constructorPrefix + "_" + (bind.empty() ? module().prefix : bind);
    V out;
    if (wire) {
      if (nestNames && !bind.empty()) {
        out = define("", "Wire(" + t + ")", t);
        module().pending.back() = name;
      } else {
        if (sourceNames && bind.empty() && name == "_wire")
          name = "_WIRE";
        if (sourceNames && !bind.empty() && bind == module().prefix &&
            bind.find('_') != string::npos &&
            module().constructorPrefix.empty() && layouts.contains(t))
          name.clear();
        out = define(name, "Wire(" + t + ")", t);
      }
      if (id != "Wire")
        connect(out, args.back());
    } else {
      require(!clock.empty() && (!reset || !this->reset.empty()),
              "register requires an active clock and any initialization needs "
              "a reset");
      // RegNext inside map can become an element of a named Scala Seq.
      // Keep its default REG label until that collection has been bound.
      bool deferred = sourceApplications && next && bind.empty() && !reset &&
                      !module().prefix.empty() &&
                      name == module().prefix + "_REG";
      out = define(
          deferred ? "" : name,
          reset ? "RegInit(" + t + ", " + clock + ", " + this->reset + ", " +
                      args[id == "RegInit" ? args.size() - 1 : 1].ref() + ")"
                : "Reg(" + t + ", " + clock + ")",
          t);
      if (deferred)
        module().pending.back() = name;
      if (enable)
        emit("when (" + args.back().ref() + ") {");
      if (sourceNames && next && vectorType(out.ty) && args[0].ty == out.ty &&
          args[0].kind == V::Signal)
        emit(out.ref() + " := " + args[0].ref());
      else if (next || enable)
        connect(out, args[0]);
      if (enable)
        emit("}");
    }
    // The RegNext element width is unknown in FIRRTL, but Scala
    // operations such as UIntToOH can use the known source width.
    if (next && !reset && out.ty == "U" && args[0].ty.size() > 1)
      out.registerInputWidth = widthOf(args[0]);
    return out;
  }
  if (id == "Mux") {
    auto sel = arg(3);
    return mux(sel, args[1], args[2]);
  }
  if (id == "Cat" || id == "VecInit") {
    vector<V> xs = args;
    if (xs.size() == 1 && (xs[0].kind == V::List || vectorType(xs[0].ty)))
      xs = items(xs.at(0));
    require(!xs.empty(), "empty " + id);
    if (id == "Cat") {
      for (auto &x : xs)
        x = asUInt(x);
      return pack(xs);
    }
    string t = xs.front().type();
    for (auto &a : xs)
      if (a.ty != t) {
        require(a.ty.starts_with("U") && t.starts_with("U"),
                "heterogeneous VecInit");
        t = bits(std::max(widthOf(data(t)), widthOf(a)));
      }
    if (sourceNames && bind.empty() && !module().prefix.empty())
      bind = "_" + module().prefix + "_WIRE";
    auto v = primitive("Wire", {data(vecType(xs.size(), t))}, bind);
    connect(v, list(std::move(xs)));
    return v;
  }
  if (id == "ShiftRegister") {
    require(args.size() == 2 || args.size() == 3,
            "expected ShiftRegister(data,count[,enable])");
    auto value = args.front();
    auto enable = args.size() == 3 ? args.back() : lit(1);
    for (int j = 0; j < args[1].count(); ++j)
      value = primitive("RegEnable", {value, enable},
                        sourceNames && !module().prefix.empty()
                            ? module().prefix + "_r"
                            : "");
    return value;
  }
  if (id == "Fill" || id == "FillInterleaved") {
    auto n = arg(2).count();
    require(n > 0, "zero Fill count");
    auto x = asUInt(args[1]);
    if (id == "FillInterleaved") {
      auto xs = items(x);
      for (auto &a : xs)
        a = primitive("Fill", {n, a}, "");
      std::reverse(xs.begin(), xs.end());
      return pack(xs);
    }
    require(n * int64_t(widthOf(x)) <= 65536, "Fill too wide");
    // Chisel lowers replication of a single bit to a constant mask mux.
    if (sourceNames && widthOf(x) == 1 && n > 1 && n < 63)
      return mux(x, lit((int64_t{1} << n) - 1, n), lit(0, n));
    vector<V> powers;
    for (; n; n >>= 1) {
      if (n & 1)
        powers.push_back(x);
      if (n > 1)
        x = joinBits(x, x);
    }
    return pack(powers);
  }
  if (id == "OHToUInt" && sourceNames && arg(1).ty.starts_with("U")) {
    auto x = arg(1);
    int n = widthOf(x);
    if (n == 1)
      return lit(0);
    int size = std::bit_ceil(unsigned(n));
    if (n < size)
      x = joinBits(lit(0, size - n), x);
    vector<V> upper;
    auto prefix = module().prefix.empty() ? string{} : module().prefix + "_";
    for (int half = size / 2; half > 1; half /= 2) {
      auto hi =
          op("bits", {x}, bits(half), {half * 2 - 1, half}, prefix + "hi");
      auto lo = op("bits", {x}, bits(half), {half - 1, 0}, prefix + "lo");
      upper.push_back(op("orr", {hi}, "U1"));
      x = binary("|", hi, lo);
    }
    x = slice(x, 1, 1);
    for (auto j = upper.rbegin(); j != upper.rend(); ++j)
      x = joinBits(*j, x);
    return x;
  }
  if (id == "OHToUInt") {
    auto xs = items(arg(1));
    require(!xs.empty(), "empty one-hot");
    auto w = std::max(1, width(xs.size()));
    V v = lit(0, w);
    for (int j = 1; j < int(xs.size()); ++j)
      v = binary("|", v, mux(xs[j], lit(j), lit(0)));
    return v;
  }
  if (id == "PriorityEncoder" || id == "PriorityEncoderOH") {
    auto xs = items(arg(1));
    require(!xs.empty(), "empty Encoder input");
    // Chisel PriorityEncoderOH selects directly from the one-hot masks,
    // with an explicit zero choice for the all-clear case.
    if (id == "PriorityEncoderOH" && sourceNames && xs.size() < 63) {
      V v = lit(0, xs.size());
      for (int j = int(xs.size()) - 1; j >= 0; --j)
        v = mux(xs[j], lit(int64_t{1} << j, xs.size()), v);
      return v;
    }
    V v = lit(xs.size() - 1, std::max(1, width(xs.size())));
    for (int j = int(xs.size()) - 2; j >= 0; --j)
      v = mux(xs[j], lit(j), v);
    if (id == "PriorityEncoderOH")
      return mux(op("orr", {asUInt(args[0])}, "U1"),
                 primitive("UIntToOH", {v, int(xs.size())}, ""), lit(0));
    return v;
  }
  if (cacheContext && id == "isWrite") {
    return hw(cacheCall(id, {arg(1).ref()}), "U1");
  }
  if (id == "numBeats1" && global.vars.contains("firstlastHelper")) {
    auto bundle = arg(1);
    auto edge = global.vars.at("edge");
    int width = select(edge, "maxLgSize").count();
    int bytes = select(select(edge, "manager"), "beatBytes").count();
    require(width > 0 && width < 31 && std::has_single_bit(unsigned(bytes)),
            "invalid TileLink transfer size");
    if (bundle.ty.starts_with("TLBundleE"))
      return lit(0);
    auto shifted =
        binary("<<", lit((1 << width) - 1, width), select(bundle, "size"));
    auto mask = op("not", {slice(shifted, width - 1, 0)}, bits(width));
    auto decoded = binary(">>", mask, V(std::countr_zero(unsigned(bytes))));
    auto opcode = select(bundle, "opcode");
    bool request = bundle.ty.starts_with("TLBundleA") ||
                   bundle.ty.starts_with("TLBundleB");
    auto valid = request ? binary("===", slice(opcode, 2, 2), lit(0))
                         : slice(opcode, 0, 0);
    return mux(valid, decoded, lit(0));
  }
  if (id == "UIntToOH") {
    require(args.size() == 1 || args.size() == 2, "UIntToOH arity");
    auto x = args[0];
    if (x.ty == "U" && x.registerInputWidth)
      x.ty = bits(x.registerInputWidth);
    if (args.size() == 2 && args[1].count() == 1)
      return lit(1);
    if (args.size() == 2 && widthOf(x) > width(args[1].count())) {
      int n = width(args[1].count());
      if (nestNames && !module().prefix.empty())
        x = op("bits", {x}, bits(n), {n - 1, 0},
               module().prefix + "_shiftAmount");
      else
        x = slice(x, n - 1, 0);
    }
    auto result = binary("<<", lit(1), x);
    if (args.size() == 2) {
      int n = args[1].count();
      if (widthOf(result) < n)
        return op("pad", {result}, bits(n), {n});
      return slice(result, n - 1, 0);
    }
    return result;
  }
  if (id == "PopCountAtLeast") {
    auto n = arg(2);
    return binary(">=", primitive("PopCount", {n}, ""), lit(args[1].count()));
  }
  if (id == "PopCount") {
    auto xs = items(arg(1));
    if (sourceNames) {
      auto count = [&](auto &self, std::span<const V> values) -> V {
        if (values.empty())
          return lit(0);
        if (values.size() == 1)
          return values[0];
        auto lo = self(self, values.first(values.size() / 2));
        auto hi = self(self, values.subspan(values.size() / 2));
        return slice(binary("+&", lo, hi), width(values.size() + 1) - 1, 0);
      };
      return count(count, xs);
    }
    require(!xs.empty(), "empty PopCount");
    int w = width(xs.size() + 1);
    V result = lit(0, w);
    for (auto &x : xs)
      result = binary("+", result, x);
    return result;
  }
  if (id == "PriorityMux" || id == "MuxCase" || id == "Mux1H") {
    bool def = id == "MuxCase";
    require(!args.empty() && args.size() <= 2 && (!def || args.size() == 2),
            "mux arity");
    vector<V> sel, xs;
    if (def || args.size() == 1) {
      for (auto &row : items(args.back())) {
        require(row.kind == V::List && row.items.size() == 2, "expected pair");
        sel.push_back(row.items[0]);
        xs.push_back(row.items[1]);
      }
    } else {
      xs = items(args[1]);
      if (inferred(args[0]) || (sourceNames && args[0].kind == V::Signal &&
                                args[0].ty.starts_with("U"))) {
        for (size_t j = 0; j < xs.size(); ++j)
          sel.push_back(slice(args[0], j, j));
      } else
        sel = items(args[0]);
    }
    require(!xs.empty() && sel.size() == xs.size(), "priority mux size");
    // Mux1H on passive Chisel aggregates is a masked OR per leaf.
    // Keep the leaves separate so unused payload fields can disappear in
    // FIRRTL, even when a wide mux feeds multiple stages of a pipeline.
    if (id == "Mux1H" &&
        (layouts.contains(xs.front().ty) || vectorType(xs.front().ty))) {
      const auto &ty = xs.front().ty;
      for (const auto &x : xs)
        require(x.ty == ty, "heterogeneous Mux1H aggregate");
      auto result = primitive("Wire", {data(ty)}, bind);
      auto lower = [&](auto &self, V dst) -> void {
        if (layouts.contains(dst.ty)) {
          for (const auto &[name, field] : layouts.at(dst.ty)) {
            require(!field.flip, "Mux1H requires a passive payload");
            self(self, select(dst, name));
          }
        } else if (vectorType(dst.ty)) {
          for (auto &elem : items(dst))
            self(self, elem);
        } else {
          require(dst.ty.starts_with("U") || dst.ty.starts_with("S"),
                  "unsupported Mux1H payload type " + dst.ty);
          string path = dst.ref().substr(result.ref().size());
          V merged;
          for (size_t j = 0; j < xs.size(); ++j) {
            auto leaf = hw(xs[j].ref() + path, dst.ty);
            auto masked = mux(sel[j], asUInt(leaf), lit(0));
            merged = j ? binary("|", merged, masked) : masked;
          }
          if (dst.ty.starts_with("S"))
            merged = op("asSInt", {merged}, dst.ty);
          connect(dst, merged);
        }
      };
      lower(lower, result);
      return result;
    }
    if (id == "Mux1H" && sourceNames) {
      // The Chisel sequence overload returns the sole element directly.
      if (sourceApplications && xs.size() == 1)
        return xs.front();
      vector<V> masked;
      for (size_t j = 0; j < xs.size(); ++j)
        masked.push_back(mux(sel[j], xs[j], lit(0)));
      auto result = masked.front();
      for (size_t j = 1; j < masked.size(); ++j)
        result = binary("|", result, masked[j]);
      return primitive("WireInit", {result.asType(), result},
                       !sourceApplications || bind.empty()
                           ? "_" + module().prefix + "_WIRE"
                           : bind);
    }
    if (id == "Mux1H") {
      V result = lit(0);
      for (size_t j = 0; j < xs.size(); ++j)
        result = binary("|", result, mux(sel[j], xs[j], lit(0)));
      return result;
    }
    auto result = def ? args.front() : xs.back();
    for (int j = int(xs.size()) - (def ? 1 : 2); j >= 0; --j)
      result = mux(sel[j], xs[j], result);
    return result;
  }
  if (id == "dontTouch") {
    require(args.size() == 1, "dontTouch takes one hardware argument");
    auto &target = args.front();
    preserve(program, *module().cls, target.ref(), target.type());
    return target;
  }
  reject("unknown Scala or Chisel function " + id);
}

void Interpreter::read(const fs::path &path) {
  auto &root = sources.emplace_back(path).root;
  operators(root);
  for (size_t j = 0; j < root.size(); ++j) {
    auto &token = root[j];
    if (token.text != "class" && token.text != "trait" &&
        token.text != "object")
      continue;
    auto remaining = Code(root).subspan(j);
    auto d = parseDecl(statementOf(remaining), path.string());
    d.product = j && root[j - 1].text == "case";
    if (d.kind == "object" && j && root[j - 1].text == "package")
      d.kind = "package";
    auto &table =
        (d.kind == "object" || d.kind == "package") ? objects : classes;
    require(table.emplace(d.name, d).second, "ambiguous declaration " + d.name);
  }
}
Decl Interpreter::parseDecl(Code input, const string &path) {
  Reader r{input};
  Decl d;
  d.kind = r.next().text;
  d.name = ident(r.next().text);
  d.path = path;
  r.take("private");
  if (r.is("["))
    r.need("[");
  if (r.is("("))
    d.constructor = r.need("(");
  if (r.is("(")) {
    d.context = r.need("(");
    require(!d.context.empty() && d.context[0].text == "implicit",
            "unsupported constructor currying for " + d.name);
  }
  if (r.take("extends")) {
    auto i = find(r.code, "{");
    d.parents = r.code.first(i);
    r.code = r.code.subspan(i);
  }
  if (r.is("{"))
    d.body = r.need("{");
  r.done();
  return d;
}

void Interpreter::inputs(const map<string, int> &params,
                         const map<string, vector<int64_t>> &sequences) {
  for (auto &[key, n] : params) {
    auto *s = &global;
    size_t pos = 0;
    for (;;) {
      auto end = key.find('.', pos);
      auto field = ident(key.substr(pos, end - pos));
      if (end == string::npos) {
        require(s->vars.emplace(field, n).second,
                "conflicting parameter " + key);
        if (strictInputs)
          unusedInputs.emplace(std::make_pair(s->id, field), key);
        break;
      }
      auto &value = s->vars[field];
      pos = end + 1;
      bool optional = key.compare(pos, 4, "get.") == 0;
      if (value.kind == V::Unit) {
        V obj(V::Object, field);
        obj.env = scope(nullptr);
        if (optional) {
          value.kind = V::Option;
          value.items = {obj};
        } else
          value = obj;
      }
      if (optional) {
        require(value.kind == V::Option, "conflicting Option " + key);
        s = value.items.at(0).env;
        pos += 4;
      } else {
        require(value.kind == V::Object, "conflicting parameter " + key);
        s = value.env;
      }
    }
  }
  // Input sequences live in the collection arena so an indexed ROM read
  // copies one literal, not the full boot image. Updates require an Array.
  for (const auto &[key, words] : sequences) {
    require(words.size() <= 65536, "input sequence too large: " + key);
    vector<V> values(words.begin(), words.end());
    auto seq = array(std::move(values));
    seq.name = "InputSeq";
    require(global.vars.emplace(ident(key), std::move(seq)).second,
            "conflicting parameter " + key);
    if (strictInputs)
      unusedInputs.emplace(std::make_pair(global.id, key), key);
  }
  for (auto &[_, d] : objects)
    if (d.kind == "package") {
      set<string> visited;
      init(d, &global, {}, visited);
    }
}

Args Interpreter::arguments(Scope *s, Code c) {
  Args result;
  for (auto a : split(c)) {
    string key;
    if (a.size() >= 2 && a[1].text == "=") {
      key = ident(a.front().text);
      a = a.subspan(2);
    }
    if (!a.empty() && a.front().text == "_" && !s->lookup("_"))
      result.emplace_back(key, lambda(s, a));
    else
      result.emplace_back(key, evaluate(s, a));
  }
  return result;
}
static Formal formal(Code c) {
  Reader field{c};
  field.take("override");
  field.take("private");
  field.take("val");
  bool mut = field.take("var");
  auto key = ident(field.next().text);
  field.need(":");
  auto at = find(field.code, "=");
  require(at, "missing parameter type");
  Code fallback;
  if (at < field.code.size()) {
    fallback = field.code.subspan(at + 1);
    require(!fallback.empty(), "missing parameter default for " + key);
  }
  return {std::move(key), mut, field.code.first(at), fallback};
}
void Interpreter::bind(Scope *s, Code params, Args args, bool top,
                       const ConstructorPlan *plan) {
  if (!params.empty() && params[0].text == "implicit") {
    for (auto param : split(params.subspan(1))) {
      Reader r{param};
      r.take("val");
      auto id = ident(r.next().text);
      r.need(":");
      if (r.take("Parameters"))
        s->vars[id] = V(V::Params, id);
      else if (global.vars.contains(id))
        s->vars[id] = readValue(&global, id);
      else
        reject("missing implicit parameter " + id);
    }
    require(args.empty(), "implicit argument list");
    return;
  }
  size_t pos = 0;
  map<string, V> named;
  for (auto &[key, value] : args)
    if (!key.empty())
      require(named.emplace(key, value).second, "duplicate argument " + key);
  auto assign = [&](const Formal &arg) {
    const auto &[key, mut, type, fallback] = arg;
    V v;
    if (pos < args.size() && args[pos].first.empty())
      v = args[pos++].second;
    else if (named.contains(key)) {
      v = named.at(key);
      named.erase(key);
    } else if (top && global.vars.contains(key)) {
      v = readValue(&global, key);
      if (v.name == "InputSeq" || (standalone && type[0].text == "Seq"))
        require(v.name == "InputSeq" && type.size() == 2 &&
                    type[0].text == "Seq" && type[1].text == "[" &&
                    type[1].args.size() == 1 && type[1].args[0].text == "Long",
                "expected Seq[Long] binding for " + key);
      if (type.size() == 1 && (type[0].text == "T" || type[0].text == "Data" ||
                               type[0].text == "UInt")) {
        require(v.count() > 0, "type argument needs positive UInt width");
        v = data(bits(v.count()));
      }
    } else {
      require(!fallback.empty(),
              "missing constructor or method argument " + key);
      v = evaluate(s, fallback);
    }
    if (type.size() == 1) {
      auto &t = type[0].text;
      if (t == "Boolean")
        v.truth();
      if (t == "Int" || t == "BigInt")
        v.host();
      if (t == "Range")
        require(v.kind == V::List && (v.name == "to" || v.name == "until"),
                "expected Scala Range for " + key);
      if (t == "Bool")
        require(v.ty == "U1", "expected Bool for " + key);
      if (t == "UInt" || t == "SInt")
        require(v.type().starts_with(t.substr(0, 1)),
                "invalid " + t + " for " + key);
    }
    s->vars[key] = std::move(v);
    if (mut)
      s->mutableVars.insert(key);
  };
  if (plan) {
    for (const auto &arg : plan->formals)
      assign(arg);
  } else
    for (auto c : split(params))
      assign(formal(c));
  require(named.empty() &&
              (pos == args.size() ||
               std::all_of(args.begin() + pos, args.end(),
                           [](auto &a) { return !a.first.empty(); })),
          "unknown or extra argument");
}

static bool implicitConstructor(const Decl &d) {
  return !d.constructor.empty() && d.constructor.front().text == "implicit";
}
static Code initializerBody(const Decl &d) {
  Code body = d.body;
  if (!body.empty() && body.front().text == "this") {
    auto n = find(body, "=>");
    require(n < body.size(), "invalid self type");
    body = body.subspan(n + 1);
  }
  return body;
}

void Interpreter::init(const Decl &d, Scope *s, Args args, set<string> &seen,
                       bool root, Initializers *defer) {
  Depth limit(*this);
  if (!seen.insert(d.name).second) {
    require(d.kind == "trait", "cyclic or duplicate parent " + d.name);
    return;
  }
  bind(s, d.constructor, std::move(args), root, d.plan);
  if (d.product) {
    V self(V::Object, d.name);
    self.env = s;
    s->vars["this"] = self;
  }
  if (!d.context.empty())
    bind(s, d.context, {});
  Initializers initializers;
  if (!defer)
    defer = &initializers;
  Reader parents{d.parents};
  while (!parents.code.empty()) {
    if (parents.is("(") && find(parents.code.front().args, "=>") <
                               parents.code.front().args.size()) {
      parents.need("(");
      if (!parents.code.empty())
        parents.need("with");
      continue;
    }
    auto name = ident(parents.next().text);
    while (parents.take("."))
      name = ident(parents.next().text);
    if (parents.is("["))
      parents.need("[");
    Args parentArgs;
    if (parents.is("("))
      parentArgs = arguments(s, parents.need("("));
    if (parents.is("(")) {
      Reader implicit{parents.need("(")};
      if (implicit.take("outer"))
        implicit.need(".");
      implicit.need("p");
      implicit.done();
    }
    if (name == "AffectsChiselPrefix" || importedTraits.contains(name))
      seen.insert(name);
    else if (linkedConnections && name == "FPUModule")
      seen.insert("Module");
    else if (classes.contains(name)) {
      if (!(d.kind == "trait" && seen.contains(name) && parentArgs.empty()))
        init(classes.at(name), s, std::move(parentArgs), seen, false, defer);
    } else if (name == "L1HellaCacheBundle" || name == "Bundle" ||
               name == "CoreBundle" || name == "BoomBundle" ||
               name == "ParameterizedBundle")
      s->bundle = true;
    else if (name == "RawModule")
      seen.insert(name);
    else if (name == "L1HellaCacheModule" || name == "Module" ||
             name == "LazyModuleImp" || name == "BoomModule" ||
             name == "CoreModule" || name == "MultiIOModule")
      seen.insert("Module");
    else
      require(name == "HasCoreParameters" || name == "HasBoomCoreParameters" ||
                  name == "HasTileParameters" ||
                  name == "HasL1ICacheParameters",
              "missing parent " + name + " for " + d.name);
    if (!parents.code.empty())
      parents.need("with");
  }
  Code body = initializerBody(d);
  // Only the outermost initializer runs the inherited bodies. RawModule
  // supplies no implicit clock or reset, and may declare ports named either.
  if (defer == &initializers && seen.contains("RawModule")) {
    for (auto key : {"clock", "reset"}) {
      s->vars.erase(key);
      module().used.erase(key);
    }
    clock.clear();
    reset.clear();
  }
  block(s, body, &d, defer);
  for (auto &[owner, work] : initializers) {
    try {
      statements(s, work);
    } catch (const std::exception &e) {
      throw std::runtime_error(owner->path + " (" + owner->name + ") " +
                               e.what());
    }
  }
}
V Interpreter::construct(string name, Args args, Scope *local) {
  if (typeLinks.contains(name)) {
    require(linkedArguments.contains(name) ? linkedArguments.at(name)(args)
                                           : args.empty(),
            "unexpected linked type arguments for " + name);
    return data(typeLinks.at(name));
  }
  auto *owner = localOwner(local, name);
  require(owner || classes.contains(name), "unknown class " + name);
  auto *s = scope(owner ? owner : &global);
  auto &decl = owner ? localClasses.at(owner).at(name) : classes.at(name);
  // An auxiliary constructor may delegate a host scalar to a primary
  // constructor with a range. Only accept a single this(...) delegation.
  auto firstType = [](Code params, const string &type) {
    auto colon = find(params, ":");
    return colon + 1 < params.size() && params[colon + 1].text == type;
  };
  if (!args.empty() && args.front().second.kind == V::Int &&
      firstType(decl.constructor, "Range")) {
    BlockPlan scanned;
    if (!decl.plan)
      scanned = prepareBlock(decl.body, &decl);
    auto &body = decl.plan ? decl.plan->block : scanned;
    for (const auto &method : body.methods) {
      if (method.name != "this" || method.groups.size() != 1)
        continue;
      auto formals = method.groups.front();
      if (!firstType(formals, "Int"))
        continue;
      auto *local = scope(s->outer);
      bind(local, formals, std::move(args));
      Reader aux{method.expr};
      Reader delegate{aux.is("{") ? aux.need("{") : aux.code};
      delegate.need("this");
      args = arguments(local, delegate.need("("));
      delegate.done();
      break;
    }
  }
  bool prefixed =
      sourceNames && circuit &&
      find(decl.parents, "AffectsChiselPrefix") < decl.parents.size();
  string saved;
  if (prefixed)
    saved = std::exchange(module().constructorPrefix, module().prefix);
  bool isolate = nestNames && circuit && !prefixed && !decl.product;
  string outer;
  if (isolate)
    outer = std::exchange(module().prefix, "");
  set<string> seen;
  init(decl, s, std::move(args), seen);
  if (isolate)
    module().prefix = std::move(outer);
  if (prefixed)
    module().constructorPrefix = std::move(saved);
  require(!seen.contains("Module") && !seen.contains("RawModule"),
          "Module constructor must use Module(new " + name + "(...))");
  if (s->bundle)
    return recordType(s->fields, s);
  V obj(V::Object, name);
  obj.env = s;
  return obj;
}

V Interpreter::instantiate(string name, Args args, bool root) {
  if (!root && families && families->contains(name)) {
    // Resolve external child constructors by their Scala values and the
    // structural ABI of their Data arguments. Equivalent payload names can
    // occur in different scopes even on a single negotiated link.
    // Flatten Scala case-class constructor arguments just as in a linked
    // module with a single specialization. Keep public vals on the child.
    Args actual = std::move(args);
    for (auto &[key, value] : actual) {
      if (value.kind == V::Object && classes.contains(value.name) &&
          classes.at(value.name).product) {
        for (auto field : split(classes.at(value.name).constructor))
          args.emplace_back(key, value.env->vars.at(field.front().text));
      } else
        args.emplace_back(key, value);
    }
    for (const auto &site : families->at(name)) {
      if (site.arguments.size() != args.size())
        continue;
      bool match = true;
      for (size_t j = 0; j < args.size(); ++j) {
        const auto &arg = args[j].second;
        if (!args[j].first.empty())
          match = false;
        if (auto n = std::get_if<int>(&site.arguments[j]))
          match &= arg.kind == V::Int && arg.host() == *n;
        else
          match &= arg.kind == V::Data &&
                   parseType(arg.ty, program.bundles).encoded ==
                       parseType(std::get<string>(site.arguments[j]),
                                 program.bundles)
                           .encoded;
      }
      if (!match)
        continue;
      V child(V::Instance, "", site.key);
      child.env = childPorts.at(site.key);
      if (classes.contains(name) && !actual.empty()) {
        auto declarations = split(classes.at(name).constructor);
        if (declarations.size() == actual.size()) {
          auto *instance = scope(nullptr);
          instance->vars = child.env->vars;
          for (size_t j = 0; j < actual.size(); ++j)
            if (declarations[j].size() >= 2 && declarations[j][0].text == "val")
              instance->vars.emplace(declarations[j][1].text, actual[j].second);
          child.env = instance;
        }
      }
      return child;
    }
    reject("unlinked specialization " + name);
  }
  if (!root && links.contains(name)) {
    auto key = links.at(name);
    V v(V::Instance, "", key);
    v.env = childPorts.at(key);
    if (linkedArguments.contains(name)) {
      require(linkedArguments.at(name)(args),
              "invalid arguments for linked " + name);
    } else if (expectedArgs.contains(name)) {
      vector<int> values;
      for (auto &[key, a] : args) {
        require(key.empty(), "linked module positional arguments only");
        if (a.kind == V::Object) {
          auto &decl = classes.at(a.name);
          require(decl.product, "linked module expects case class");
          for (auto param : split(decl.constructor))
            values.push_back(a.env->vars.at(param.front().text).count());
        } else
          values.push_back(a.count());
      }
      require(values == expectedArgs.at(name),
              "parameter mismatch for linked " + name);
    } else
      require(args.empty(), "linked module with explicit arguments " + name);
    return v;
  }
  require(classes.contains(name), "unknown module " + name);
  string signature = name;
  for (auto &[key, a] : args) {
    if (a.kind == V::Signal)
      a = a.asType();
    signature += ";" + key + "=" + to_string(a.kind) + ":" + a.name + ":" +
                 a.ty + ":" + to_string(a.i) + ":" + to_string(a.flip);
    if (a.kind != V::Int && a.kind != V::Data)
      signature += "@" + to_string(scopes.size());
  }
  require(!building.contains(signature), "recursive instantiation " + name);
  if (!cache.contains(signature)) {
    require(cache.size() < 10000, "too many module specializations");
    auto key = variant(name, ++variants[name]);
    if (aliases.contains(key))
      key = aliases.at(key);
    require(!program.classes.contains(key) ||
                (!standalone && program.classes.at(key).ports.empty() &&
                 program.classes.at(key).body.empty()),
            "module name collision " + key);
    bool declared = program.classes.contains(key);
    auto &cls = program.classes[key];
    cls.name = key;
    cls.base = sourceApplications ? name : key;
    auto *env = scope(&global);
    auto *ports = scope(nullptr);
    auto *outer = circuit;
    Circuit instance{&cls, ports, {"clock", "reset"}, {}, {}, {}};
    circuit = &instance;
    auto savedClock = clock, savedReset = reset;
    clock = "clock";
    reset = "reset";
    env->vars["clock"] = hw("clock", "Clock");
    env->vars["reset"] = hw("reset", root && standalone ? "U1" : "Reset");
    building.insert(signature);
    if (root && beforeRoot)
      beforeRoot(env);
    set<string> seen;
    init(classes.at(name), env, std::move(args), seen, root);
    instance.resolveNames(program);
    bool raw = seen.contains("RawModule");
    if (raw)
      require(!seen.contains("Module"), "mixed clocked and raw module");
    if (raw)
      rawModules.insert(key);
    require(raw || seen.contains("Module"), name + " does not extend a module");
    using namespace program_detail;
    cls.ports =
        raw ? word(ports->fields.size())
            : word(2 + ports->fields.size()) + field("clock", false) + char(3) +
                  field("reset", false) +
                  parseType(env->vars.at("reset").ty, program.bundles).encoded;
    for (auto &[id, v] : ports->fields)
      cls.ports +=
          field(id, !v.flip) + parseType(v.ty, program.bundles).encoded;
    clock = savedClock;
    reset = savedReset;
    circuit = outer;
    building.erase(signature);
    // Constructor arguments such as display strings may differ even when
    // the generated hardware is identical. Compare complete exports first.
    if (sourceApplications && !program.directives.contains(key)) {
      for (const auto &[prior, _] : childPorts) {
        auto &other = program.classes.at(prior);
        if (other.base == name && !program.directives.contains(prior) &&
            cls.ports == other.ports && cls.body == other.body) {
          if (declared) {
            cls = {};
            cls.name = cls.base = key;
          } else {
            program.classes.erase(key);
          }
          --variants[name];
          cache[signature] = prior;
          break;
        }
      }
    }
    if (!cache.contains(signature)) {
      cache[signature] = key;
      childPorts[key] = ports;
    }
  }
  auto key = cache.at(signature);
  V instance(V::Instance, "", key);
  instance.env = childPorts.at(key);
  return instance;
}

V Interpreter::build(const string &name, Args args, string bind) {
  auto child = instantiate(name, std::move(args));
  if (sourceNames && bind.empty() && !module().prefix.empty()) {
    auto &m = module();
    auto index = m.serial[m.prefix + "[]"]++;
    bind = m.prefix + "_" + to_string(index);
  }
  if (cacheContext && !bind.empty()) {
    child.name = module().temporary();
    module().pending.back() = bind;
  } else
    child.name = module().fresh(bind.empty() ? name : bind);
  if (diplomacy && diplomacy->absent.contains(name))
    for (const auto &path : diplomacy->absent.at(name))
      missingPaths.insert(child.name + "." + path);
  module().instances.insert(child.name);
  emit("val " + child.name + " = Module(" + child.ty + ")");
  if (!rawModules.contains(child.ty)) {
    require(!clock.empty() && !reset.empty(),
            "clocked child needs clock and reset");
    emit(child.name + ".clock := " + clock);
    emit(child.name + ".reset := " + reset);
  }
  return child;
}

V Interpreter::lookup(Scope *s, string key) {
  if (auto where = s->lookup(key))
    return readValue(where, key);
  if (objects.contains(key)) {
    if (!objectValues.contains(key)) {
      auto *env = scope(&global);
      objectValues[key] = env;
      set<string> seen;
      init(objects.at(key), env, {}, seen);
    }
    V v(V::Object, key);
    v.env = objectValues.at(key);
    return v;
  }
  reject("unknown Scala identifier " + key);
}

void Interpreter::pattern(Scope *s, Code pat, V v) {
  Reader r{pat};
  r.take("case");
  auto key = r.next();
  if (key.text == "(") {
    auto parts = split(key.args);
    if (parts.size() == 1) {
      pattern(s, parts.front(), v);
      return;
    }
    require(v.kind == V::List && v.items.size() == parts.size(),
            "tuple pattern mismatch");
    for (size_t i = 0; i < parts.size(); ++i)
      pattern(s, parts[i], v.items[i]);
  } else
    s->vars[ident(key.text)] = std::move(v);
  if (!r.take(":"))
    r.done();
}

// Distinguish method _ (eta expansion) from a placeholder used as an
// operand, such as !_, ~_, or x + _.
static bool etaExpansion(Code c) {
  if (c.size() < 2 || c.back().text != "_")
    return false;
  auto &prev = c[c.size() - 2].text;
  return prev != "!" && prev != "~" && !precedence.contains(prev);
}

V Interpreter::lambda(Scope *s, Code c) {
  require(!c.empty(), "missing lambda");
  auto arrow = find(c, "=>");
  V fn(V::Function);
  fn.env = s;
  if (arrow == c.size() && etaExpansion(c))
    return evaluate(s, c.first(c.size() - 1));
  if (arrow < c.size()) {
    fn.pattern = c.first(arrow);
    fn.expr = c.subspan(arrow + 1);
  } else if (c.size() == 1 && s->lookup(c[0].text) &&
             (lookup(s, c[0].text).kind == V::Function ||
              lookup(s, c[0].text).kind == V::Object))
    return lookup(s, c[0].text);
  else
    fn.expr = c;
  return fn;
}

V Interpreter::call(V fn, Args args) {
  Depth limit(*this);
  if (fn.kind == V::Object)
    fn = select(fn, "apply");
  require(fn.kind == V::Function, "not a method " + fn.name);
  auto *s = scope(fn.env);
  if (!fn.name.empty()) {
    if (!fn.items.empty()) {
      auto overloads = fn.items;
      fn.items.clear();
      overloads.push_back(fn);
      bool found = false;
      for (auto &cand : overloads) {
        if (cand.groups.empty())
          continue;
        auto fields = split(cand.groups.front());
        if (fields.size() != args.size())
          continue;
        bool match = true;
        for (size_t i = 0; i < args.size(); ++i) {
          auto t = fields[i];
          auto colon = find(t, ":");
          if (colon + 1 >= t.size())
            continue;
          auto kind = t[colon + 1].text;
          auto &a = args[i].second;
          if (kind == "Seq" || kind == "List")
            match &= a.kind == V::List || vectorType(a.ty);
          if (kind == "UInt" || kind == "Bool")
            match &= a.ty.starts_with("U");
          if (kind == "Int")
            match &= a.kind == V::Int;
        }
        if (match) {
          fn = cand;
          found = true;
          break;
        }
      }
      require(found, "no applicable overload for " + fn.name);
    }
    if (!fn.groups.empty()) {
      bind(s, fn.groups.front(), std::move(args));
      fn.groups.erase(fn.groups.begin());
      if (!fn.groups.empty() && !fn.groups.front().empty() &&
          fn.groups.front().front().text == "implicit" &&
          find(fn.groups.front(), "SourceInfo") < fn.groups.front().size())
        fn.groups.erase(fn.groups.begin());
      if (!fn.groups.empty() && !fn.groups.front().empty() &&
          fn.groups.front().front().text == "implicit" &&
          find(fn.groups.front(), "Parameters") < fn.groups.front().size()) {
        bind(s, fn.groups.front(), {});
        fn.groups.erase(fn.groups.begin());
      }
      if (!fn.groups.empty()) {
        fn.env = s;
        return fn;
      }
    } else
      require(args.empty(), "parameterless def " + fn.name);
  } else {
    vector<V> values;
    for (auto &arg : args)
      values.push_back(arg.second);
    if (!fn.pattern.empty()) {
      if (values.size() == 1)
        pattern(s, fn.pattern, values.front());
      else
        pattern(s, fn.pattern, list(std::move(values)));
    } else if (values.size() == 1)
      s->vars["_"] = values.front();
    else if (values.size() == 2 && fn.expr.size() == 3 &&
             fn.expr.front().text == "_" && fn.expr.back().text == "_")
      return binary(fn.expr[1].text, values[0], values[1]);
    else
      reject("unsupported placeholder expression");
  }
  return block(s, fn.expr);
}

V Interpreter::collection(Scope *s, V x, string key, Reader &r) {
  bool option = x.kind == V::Option;
  auto xs = items(x);
  int n = xs.size();
  if (key == "size" || key == "length")
    return n;
  if (key == "isEmpty" || key == "nonEmpty" || key == "isDefined")
    return int(key == "isEmpty" ? n == 0 : n != 0);
  if (key == "distinct") {
    set<string> seen;
    vector<V> result;
    auto repr = [](auto &self, const V &v) -> string {
      if (v.kind == V::Int)
        return "i" + to_string(v.i);
      if (v.kind == V::Text)
        return "s" + to_string(v.name.size()) + ":" + v.name;
      require(v.kind == V::List, "distinct requires Scala values");
      string key = "(";
      for (auto &x : v.items)
        key += self(self, x) + ",";
      return key + ")";
    };
    for (auto &x : xs)
      if (seen.insert(repr(repr, x)).second)
        result.push_back(x);
    return list(std::move(result));
  }
  if (key == "transpose") {
    vector<V> columns;
    for (int j = 0; j < n; ++j) {
      auto row = items(xs[j]);
      if (!j)
        columns.resize(row.size(), list({}));
      require(row.size() == columns.size(), "transpose requires uniform rows");
      for (size_t k = 0; k < row.size(); ++k)
        columns[k].items.push_back(row[k]);
    }
    return list(std::move(columns));
  }
  if (key == "indices") {
    vector<V> out;
    for (int i = 0; i < n; ++i)
      out.emplace_back(i);
    return list(std::move(out));
  }
  if (key == "sorted") {
    std::sort(xs.begin(), xs.end(),
              [](const V &a, const V &b) { return a.host() < b.host(); });
    return list(std::move(xs));
  }
  if (key == "reverse") {
    std::reverse(xs.begin(), xs.end());
    return list(std::move(xs));
  }
  if (key == "toArray")
    return array(std::move(xs));
  if (key == "toSeq" || key == "toList" || key == "toVector")
    return list(std::move(xs));
  if (key == "head" || key == "last" || key == "tail" || key == "init") {
    require(n > 0, "empty collection " + key);
    if (key == "head")
      return xs.front();
    if (key == "last")
      return xs.back();
    if (key == "tail")
      xs.erase(xs.begin());
    else
      xs.pop_back();
    return list(std::move(xs));
  }
  if (key == "take" || key == "drop" || key == "takeRight" ||
      key == "dropRight") {
    int len = std::min(n, evaluate(s, r.need("(")).count());
    if (key.ends_with("Right"))
      len = n - len;
    if (key == "take" || key == "dropRight")
      xs.resize(len);
    else
      xs.erase(xs.begin(), xs.begin() + len);
    return list(std::move(xs));
  }
  if (key == "unzip") {
    vector<V> left, right;
    for (auto &row : xs) {
      require(row.kind == V::List && row.items.size() == 2,
              "unzip expects pairs");
      left.push_back(row.items[0]);
      right.push_back(row.items[1]);
    }
    return list({list(std::move(left)), list(std::move(right))});
  }
  if (key == "indexOf" || key == "contains") {
    auto item = evaluate(s, r.need("("));
    for (int j = 0; j < n; ++j)
      if (binary("==", xs[j], item).truth())
        return key == "contains" ? 1 : j;
    return key == "contains" ? 0 : -1;
  }
  if (key == "zipWithIndex") {
    for (int j = 0; j < n; ++j)
      xs[j] = list({xs[j], j});
    return list(std::move(xs));
  }
  if (key == "zip")
    return binary("zip", x, evaluate(s, r.need("(")));
  if (key == "sum" || key == "product") {
    V result = key == "sum" ? 0 : 1;
    for (auto &item : xs)
      result = binary(key == "sum" ? "+" : "*", result, item);
    return result;
  }
  if (key == "flatten") {
    vector<V> result;
    for (auto &item : xs)
      for (auto &y : items(item))
        result.push_back(y);
    return list(std::move(result));
  }
  bool right = key.ends_with("Right"), scan = key.starts_with("scan"),
       fold = key.starts_with("fold"), reduce = key.starts_with("reduce");
  V state;
  if (scan || fold)
    state = evaluate(s, r.need("("));
  if (reduce) {
    require(!xs.empty(), "reduce on empty sequence");
    state = right ? xs.back() : xs.front();
  }
  auto expr = r.is("{") ? r.need("{") : r.need("(");
  auto fn = lambda(s, expr);
  vector<V> result;
  if (scan)
    result.push_back(state);
  for (int j = int(reduce); j < n; ++j) {
    auto &item = xs[right ? n - j - 1 : j];
    if (scan || fold || reduce) {
      state =
          call(fn, {{"", right ? item : state}, {"", right ? state : item}});
      if (scan)
        result.push_back(state);
      continue;
    }
    auto v = call(fn, {{"", item}});
    if (key == "indexWhere") {
      if (v.truth())
        return j;
    } else if (key == "map")
      result.push_back(v);
    else if (key == "filter" || key == "filterNot") {
      if (v.truth() == (key == "filter"))
        result.push_back(item);
    } else if (key == "flatMap") {
      for (auto &q : items(v))
        result.push_back(q);
    } else if (key == "exists") {
      if (v.truth())
        return 1;
    } else if (key == "forall") {
      if (!v.truth())
        return 0;
    } else
      require(key == "foreach", "unsupported sequence operation " + key);
  }
  if (key == "indexWhere")
    return -1;
  if (reduce || fold)
    return state;
  if (key == "foreach")
    return {};
  if (key == "exists" || key == "forall")
    return int(key == "forall");
  if (right)
    std::reverse(result.begin(), result.end());
  auto v = list(std::move(result));
  if (option)
    v.kind = V::Option;
  return v;
}

V Interpreter::evaluate(Scope *s, Code c, string bindName) {
  Depth limit(*this);
  Reader r{c};
  require(!c.empty(), "empty expression");
  if (auto m = find(c, "match"); m < c.size()) {
    require(m + 2 == c.size() && c[m + 1].text == "{", "expected match cases");
    auto subject = evaluate(s, c.first(m));
    Code cases = c[m + 1].args;
    while (!cases.empty()) {
      Reader arm{cases};
      arm.need("case");
      auto patternToken = arm.next();
      auto pred = patternToken.text;
      if (pred == "(" || arm.is(":")) {
        auto *branch = scope(s);
        auto typed = [&](Reader &r, const V &value) {
          auto bind = r.next().text;
          r.need(":");
          auto expected = r.next().text;
          if (bind != "_")
            branch->vars[bind] = value;
          return (expected == "TLDataChannel" &&
                  value.ty.starts_with("TLBundle") && value.ty.size() > 8 &&
                  value.ty[8] != 'E') ||
                 value.ty == expected || value.ty.starts_with(expected + "_");
        };
        bool match = true;
        if (pred == "(") {
          auto parts = split(patternToken.args);
          match =
              subject.kind == V::List && subject.items.size() == parts.size();
          for (size_t j = 0; match && j < parts.size(); ++j) {
            Reader member{parts[j]};
            match = typed(member, subject.items[j]);
            member.done();
          }
        } else {
          Reader member{cases.subspan(1)};
          match = typed(member, subject);
          arm = member;
        }
        arm.need("=>");
        auto end = find(arm.code, "case");
        if (match)
          return block(branch, arm.code.first(end));
        cases = arm.code.subspan(end);
        continue;
      }
      auto payload = pred == "Some" ? arm.need("(") : Code{};
      arm.need("=>");
      auto stop = find(arm.code, "case");
      bool variable = !pred.empty() &&
                      std::islower(static_cast<unsigned char>(pred.front())) &&
                      pred != "true" && pred != "false";
      bool matches = pred == "_" || variable;
      if (!matches) {
        if (pred == "Some" || pred == "None") {
          require(subject.kind == V::Option, "expected Option pattern");
          matches = subject.items.empty() == (pred == "None");
        } else if (objects.contains(pred) && subject.kind == V::Object)
          matches = subject.env == lookup(s, pred).env;
        else if (pred == "true" || pred == "false")
          matches = subject.truth() == (pred == "true");
        else if (pred.size() >= 2 && pred.front() == '"' &&
                 pred.back() == '"') {
          require(subject.kind == V::Text, "expected a string match subject");
          matches = subject.name == pred.substr(1, pred.size() - 2);
        } else {
          require(!pred.empty() &&
                      pred.find_first_not_of("0123456789") == string::npos,
                  "unsupported Scala pattern " + pred);
          matches = subject.host() == std::stoll(pred);
        }
      }
      if (matches) {
        auto *branch = scope(s);
        if (variable)
          branch->vars[pred] = subject;
        if (pred == "Some")
          pattern(branch, payload, subject.items.at(0));
        return block(branch, arm.code.first(stop));
      }
      cases = arm.code.subspan(stop);
    }
    reject("unmatched Scala value");
  }
  if (r.is("for"))
    return statement(s, c);
  if (etaExpansion(c))
    return evaluate(s, c.first(c.size() - 1));
  if (r.is("return"))
    reject("unsupported nonlocal return");
  if (find(c, "=>") < c.size())
    return lambda(s, c);
  if (r.take("if")) {
    bool enabled = evaluate(s, r.need("(")).truth();
    size_t alt = 0, nested = 0;
    while (alt < r.code.size()) {
      auto &token = r.code[alt].text;
      if (token == "if")
        ++nested;
      else if (token == "else") {
        if (!nested)
          break;
        --nested;
      }
      ++alt;
    }
    if (!enabled && alt == r.code.size())
      return {};
    auto arm = enabled ? r.code.first(alt) : r.code.subspan(alt + 1);
    if (arm.size() == 1 && arm.front().text == "{")
      return block(scope(s), arm[0].args);
    return statement(scope(s), arm);
  }

  size_t pos = 0;
  int best = 100;
  for (size_t j = 1; j + 1 < c.size(); ++j) {
    if (c[j - 1].text == "." || c[j + 1].text == ".")
      continue;
    auto it = precedence.find(c[j].text);
    if (it == precedence.end())
      continue;
    if ((c[j].text == "-" || c[j].text == "+") &&
        precedence.contains(c[j - 1].text))
      continue;
    if (it->second < best || (it->second == best && c[j].text != "+:")) {
      pos = j;
      best = it->second;
    }
  }
  if (pos) {
    auto key = c[pos].text;
    auto left = evaluate(s, c.first(pos));
    auto rhs = c.subspan(pos + 1);
    if (key == "map" || key == "flatMap" || key == "filter" ||
        key == "reduce" || key == "foreach") {
      Reader after{rhs};
      auto result = collection(s, left, key, after);
      after.done();
      return result;
    }
    if (key == "&&" && left.kind == V::Int && !left.truth())
      return 0;
    if (key == "||" && left.kind == V::Int && left.truth())
      return 1;
    if (key == "until" || key == "to" || key == "by") {
      int64_t lo = 0, hi = 0, step = 1;
      bool inclusive = key == "to";
      if (key == "by") {
        require(left.kind == V::List &&
                    (left.name == "to" || left.name == "until"),
                "by requires a range");
        inclusive = left.name == "to";
        lo = left.i;
        hi = std::stoll(left.ty);
        step = evaluate(s, rhs).host();
      } else {
        lo = left.host();
        hi = evaluate(s, rhs).host();
        require(hi <= INT32_MAX && hi >= INT32_MIN, "invalid range");
      }
      require(step != 0 && step <= INT32_MAX && step >= INT32_MIN &&
                  lo <= INT32_MAX && lo >= INT32_MIN,
              "invalid range step");
      // Keep the endpoint until by supplies the signed stride. Exclusive
      // bounds fit in Int64 even at the two limits of a Scala Int.
      V out(V::List, inclusive ? "to" : "until", to_string(hi));
      out.i = lo;
      out.decimal = step;
      auto end = hi + (inclusive ? (step > 0 ? 1 : -1) : 0);
      for (int64_t i = lo; step > 0 ? i < end : i > end; i += step) {
        require(out.items.size() < 65536, "excessive range");
        out.items.emplace_back(i);
      }
      return out;
    }
    return binary(key, left, evaluate(s, rhs));
  }
  if (r.take("!")) {
    auto x = evaluate(s, r.code);
    if (x.kind == V::Int)
      return !x.truth();
    require(widthOf(x) == 1, "expected Bool after !");
    return binary("===", x, lit(0));
  }
  if (r.take("~")) {
    auto x = evaluate(s, r.code);
    if (x.kind == V::Int)
      return ~x.i;
    return op("not", {x}, x.ty);
  }
  if (r.take("-")) {
    if (r.code.size() == 1)
      return binary("-", 0, evaluate(s, r.code));
    if (r.code.size() >= 3 && r.code[1].text == "." && r.code[2].text == "S") {
      auto i = -evaluate(s, r.code.first(1)).host();
      r.next();
      r.need(".");
      r.need("S");
      auto w = r.is("(") ? evaluate(s, r.need("(")).count() : 0;
      auto v = lit(i, w, true);
      if (r.take(".")) {
        r.need("asUInt");
        v = asUInt(v);
      }
      r.done();
      return v;
    }
    auto x = evaluate(s, r.code);
    return op("neg", {x}, "S" + to_string(widthOf(x) + 1));
  }
  auto &first = r.next();
  auto id = first.text;
  V v;
  if (id.size() == 3 && id[0] == '\'' && id[2] == '\'')
    v = int(id[1]);
  else if (id == "'") {
    auto token = r.next().text;
    require(token.size() == 1, "unsupported character literal");
    r.need("'");
    v = int(token[0]);
  } else if (id == "Option" && r.take(".")) {
    v = V(V::Option);
    if (r.take("empty")) {
      if (r.is("["))
        r.need("[");
    } else {
      bool unless = r.take("unless");
      if (!unless)
        r.need("when");
      bool enable = evaluate(s, r.need("(")).truth() != unless;
      auto body = r.is("{") ? r.need("{") : r.need("(");
      if (enable)
        v.items.push_back(block(scope(s), body));
    }
  } else if (id == "PlusArg" && r.take(".")) {
    r.need("timeout");
    auto args = arguments(s, r.need("("));
    auto count = evaluate(s, r.need("("));
    require(args.size() == 2 && args.at(0).first == "name" &&
                args.at(1).first == "docstring",
            "timeout parameters");
    auto module = build("PlusArgTimeout", {}, "");
    connect(select(select(module, "io"), "count"), count);
    return {};
  } else if (id == "MuxLookup") {
    auto args = arguments(s, r.need("("));
    require(args.size() == 2, "MuxLookup arity");
    auto pairs = items(evaluate(s, r.need("(")));
    v = args[1].second;
    for (auto it = pairs.rbegin(); it != pairs.rend(); ++it) {
      require(it->items.size() == 2, "invalid MuxLookup case");
      v = mux(binary("===", args[0].second, it->items.front()),
              it->items.back(), v);
    }
  } else if (id == "property" && r.take(".")) {
    // In the default release configuration Rocket has no active coverage
    // backend. The arguments are still evaluated for their Chisel effects.
    r.need("cover");
    auto args = arguments(s, r.need("("));
    r.done();
    require((args.size() == 2 || args.size() == 3) &&
                widthOf(args[0].second) == 1 &&
                args[1].second.kind == V::Text &&
                (args.size() == 2 || args[2].second.kind == V::Text),
            "bad cover operands");
    return {};
  } else if (id == "s" && !r.code.empty() &&
             r.code.front().text.starts_with('"')) {
    string raw = r.next().text, text;
    for (size_t j = 1; j + 1 < raw.size(); ++j) {
      if (raw[j] != '$') {
        text += raw[j];
        continue;
      }
      bool braced = raw[j + 1] == '{';
      if (braced)
        ++j;
      auto first = ++j;
      while (
          j + 1 < raw.size() &&
          (std::isalnum(static_cast<unsigned char>(raw[j])) || raw[j] == '_'))
        ++j;
      auto x = lookup(s, ident(raw.substr(first, j - first)));
      while (braced && j < raw.size() && raw[j] == '.') {
        auto start = ++j;
        while (
            j < raw.size() &&
            (std::isalnum(static_cast<unsigned char>(raw[j])) || raw[j] == '_'))
          ++j;
        x = select(x, ident(raw.substr(start, j - start)));
      }
      if (braced)
        require(j < raw.size() && raw[j] == '}', "malformed interpolation");
      else
        --j;
      text += x.kind == V::Text ? x.name : to_string(x.host());
    }
    v = V(V::Text, text);
  } else if (id == "prefix" && r.is("(")) {
    auto prefix = evaluate(s, r.need("("));
    require(prefix.kind == V::Text, "prefix requires string");
    auto &m = module();
    auto saved = m.prefix;
    if (!m.prefix.empty())
      m.prefix += "_";
    m.prefix += ident(prefix.name);
    v = block(scope(s), r.need("{"));
    m.prefix = std::move(saved);
  } else if (cacheContext && id == "TLArbiter") {
    r.need(".");
    r.need("lowestFromSeq");
    auto args = arguments(s, r.need("("));
    require(args.size() == 3 && args[0].second.name == "edge" &&
                args[2].second.kind == V::List,
            "invalid TLArbiter request");
    auto sink = args[1].second;
    auto payload = select(sink, "bits").ty;
    vector<string> channels{sink.ref(), payload};
    for (auto &channel : args[2].second.items) {
      require(select(channel, "bits").ty == payload,
              "inconsistent TileLink arbitration");
      channels.push_back(channel.ref());
    }
    cacheCall("lowestFromSeq", channels);
  } else if (id == "DescribedSRAM") {
    map<string, V> named;
    for (auto &[key, value] : arguments(s, r.need("(")))
      require(named.emplace(key, std::move(value)).second,
              "duplicate DescribedSRAM argument " + key);
    for (auto key : {"name", "desc", "size", "data"})
      require(named.contains(key),
              "missing DescribedSRAM argument " + string(key));
    require(named.size() == 4 && named.at("name").kind == V::Text &&
                named.at("desc").kind == V::Text,
            "invalid DescribedSRAM arguments");
    v = primitive("SyncReadMem", {named.at("size"), named.at("data")},
                  ident(named.at("name").name));
  } else if (id == "withReset" || id == "withClock") {
    auto &target = id == "withReset" ? reset : clock;
    auto previous = target;
    target = evaluate(s, r.need("(")).ref();
    auto expr = r.need("{");
    if (expr.size() == 2 && expr.front().text == "Module")
      v = evaluate(s, expr, bindName);
    else
      v = block(scope(s), expr);
    target = previous;
  } else if (id == "collection") {
    r.need(".");
    r.need("mutable");
    r.need(".");
    r.need("ArrayBuffer");
    if (r.is("["))
      r.need("[");
    auto initial = r.need("(");
    if (initial.empty())
      v = list({});
    else {
      auto n = find(initial, ":");
      require(n + 3 == initial.size() && initial[n + 1].text == "_" &&
                  initial[n + 2].text == "*",
              "expected varargs");
      v = list(items(evaluate(s, initial.first(n))));
    }
    v.name = "ArrayBuffer";
  } else if (id == "(") {
    auto parts = split(first.args);
    if (parts.size() == 1)
      v = evaluate(s, parts[0], bindName);
    else {
      vector<V> values;
      for (auto code : parts)
        values.push_back(evaluate(s, code));
      v = list(std::move(values));
      v.name = "Tuple";
    }
  } else if (id == "{")
    v = block(scope(s), first.args);
  else if (id == "false" || id == "true")
    v = int(id == "true");
  else if (id == "None")
    v = V(V::Option);
  else if (id == "Nil")
    v = list({});
  else if (id == "DontCare" || id == "null")
    v = V(V::Unit, id);
  else if (id.front() == '"') {
    auto str = id.substr(1, id.size() - 2);
    if (r.code.size() >= 2 && r.code[0].text == "." && r.code[1].text == "U") {
      require(str.size() >= 2, "empty UInt literal");
      int radix = str[0] == 'h'   ? 16
                  : str[0] == 'b' ? 2
                  : str[0] == 'o' ? 8
                  : str[0] == 'd' ? 10
                                  : 0;
      require(radix, "missing UInt radix");
      size_t used;
      auto n = std::stoll(str.substr(1), &used, radix);
      require(used + 1 == str.size(), "invalid UInt literal");
      v = n;
    } else
      v = V(V::Text, str);
  } else if (std::isdigit(static_cast<unsigned char>(id.front())))
    v = std::stoll(id, nullptr, id.starts_with("0x") ? 16 : 10);
  else if (id == "math") {
    r.need(".");
    auto method = r.next().text;
    auto args = arguments(s, r.need("("));
    if ((method == "max" || method == "min") && args.size() == 2)
      v = binary(method, args[0].second, args[1].second);
    else if (method == "abs" && args.size() == 1) {
      auto n = args[0].second.host();
      require(n != INT64_MIN, "absolute value overflow");
      v = n < 0 ? -n : n;
    } else if (method == "sqrt" && args.size() == 1)
      v = real(std::sqrt(numeric(args[0].second)));
    else if (method == "pow" && args.size() == 2)
      v = real(std::pow(numeric(args[0].second), numeric(args[1].second)));
    else
      reject("unsupported math method " + method);
  } else if (id == "BigDecimal")
    v = real(numeric(evaluate(s, r.need("("))));
  else if (id == "Module") {
    Reader ctor{r.need("(")};
    ctor.need("new");
    auto target = ident(ctor.next().text);
    while (ctor.take("."))
      target = ident(ctor.next().text);
    if (ctor.is("["))
      ctor.need("[");
    auto args = ctor.is("(") ? arguments(s, ctor.need("(")) : Args{};
    if (tileBoundary && ctor.is("(")) {
      auto supplied = arguments(s, ctor.need("("));
      require(!supplied.empty() && supplied.back().second.kind == V::Params &&
                  (supplied.size() == 1 ||
                   (supplied.size() == 2 && supplied[0].second.name == "edge")),
              "invalid implicit constructor arguments");
    }
    ctor.done();
    v = build(target, std::move(args), bindName);
  } else if (id == "new") {
    auto name = ident(r.next().text);
    if (r.is("["))
      r.need("[");
    auto args = r.is("(") ? arguments(s, r.need("(")) : Args{};
    if (name == "Bundle" ||
        ((name == "BoomBundle" || name == "CoreBundle") && r.is("{"))) {
      auto fields = scope(s);
      fields->bundle = true;
      block(fields, r.need("{"));
      v = recordType(fields->fields, fields);
    } else if (name == "QueueIO" && !classes.contains(name)) {
      require(args.size() == 2, "QueueIO arity");
      auto dec = primitive("Decoupled", {args[0].second}, "");
      auto fields = scope(s);
      fields->bundle = true;
      fields->fields = {
          {"enq", data(dec.ty, true)},
          {"deq", dec},
          {"count", data(bits(width(args[1].second.count() + 1)))}};
      if (r.is("{"))
        block(fields, r.need("{"));
      v = recordType(fields->fields, fields);
    } else if (name == "DecoupledIO" || name == "ValidIO") {
      require(args.size() == 1, "wrong IO constructor");
      v = primitive(name, {args[0].second}, "");
    } else
      v = construct(name, std::move(args), s);
  } else if ((id == "Seq" || id == "Array" || id == "List" || id == "Vector" ||
              id == "VecInit") &&
             r.is(".")) {
    r.need(".");
    auto mode = r.next().text;
    require(mode == "fill" || mode == "tabulate" || mode == "range",
            "unknown collection constructor " + mode);
    auto sizes = arguments(s, r.need("("));
    require(!sizes.empty() && sizes.size() <= 4,
            "invalid collection dimensions");
    vector<V> values;
    if (mode == "range") {
      require(sizes.size() == 2, "range arity");
      for (int i = sizes[0].second.count(); i < sizes[1].second.count(); ++i)
        values.emplace_back(i);
      v = id == "Array" ? array(std::move(values)) : list(std::move(values));
    } else {
      size_t total = 1;
      for (auto &[_, size] : sizes) {
        total *= size.count();
        require(total <= 65536, "excessive collection size");
      }
      auto expr = r.is("{") ? r.need("{") : r.need("(");
      auto fn = mode == "tabulate" ? lambda(s, expr) : V{};
      Args indices;
      auto loop = [&](auto &self, size_t depth) -> V {
        if (depth == sizes.size())
          return mode == "tabulate" ? call(fn, indices) : block(scope(s), expr);
        vector<V> out;
        for (int j = 0; j < sizes[depth].second.count(); ++j) {
          indices.emplace_back("", j);
          out.push_back(self(self, depth + 1));
          indices.pop_back();
        }
        if (id == "VecInit")
          return primitive("VecInit", std::move(out),
                           depth == 0 ? bindName : "");
        if (id == "Array")
          return array(std::move(out));
        return list(std::move(out));
      };
      v = loop(loop, 0);
    }
  } else {
    if (r.is("["))
      r.need("[");
    if (r.is("(") && !s->lookup(id) && implicitApply(s, id))
      v = construct(id, arguments(s, r.need("(")), s);
    else if (s->lookup(id) ||
             (objects.contains(id) && id != "Decoupled" && id != "Valid"))
      v = lookup(s, id);
    else if (r.is("(")) {
      auto args = arguments(s, r.need("("));
      vector<V> values;
      for (auto &[name, x] : args) {
        require(name.empty() || (id == "UInt" && name == "width") ||
                    (id.starts_with("Reg") && (name == "init" || name == "t")),
                "named argument " + name + " unsupported for " + id);
        values.push_back(x);
      }
      v = primitive(id, std::move(values), bindName);
    } else
      reject("unknown Scala identifier " + id);
  }
  static const set<string> collections = {
      "map",       "flatMap",    "filter",      "filterNot",    "foreach",
      "reduce",    "reduceLeft", "reduceRight", "scanLeft",     "scanRight",
      "foldLeft",  "foldRight",  "zip",         "zipWithIndex", "flatten",
      "size",      "length",     "indices",     "reverse",      "sorted",
      "head",      "last",       "tail",        "init",         "take",
      "drop",      "takeRight",  "dropRight",   "isEmpty",      "nonEmpty",
      "isDefined", "forall",     "exists",      "sum",          "product",
      "toSeq",     "toList",     "toVector",    "toArray",      "indexWhere",
      "distinct",  "transpose",  "unzip",       "indexOf",      "contains"};
  for (;;) {
    if (v.kind == V::Function && !v.name.empty() && v.groups.empty()) {
      auto fn = std::move(v);
      v = call(fn, {});
      if (fn.lazy)
        fn.env->vars[fn.name] = v;
    }
    if (r.code.empty())
      return v;
    if (r.is("(") || r.is("{")) {
      auto group = r.is("(") ? r.need("(") : r.need("{");
      auto args = arguments(s, group);
      if (v.kind == V::Params) {
        require(args.size() == 1, "expected parameter key");
        v = args[0].second;
      } else if (v.kind == V::Object || v.kind == V::Function)
        v = call(v, std::move(args));
      else {
        vector<V> indices;
        for (auto &a : args)
          indices.push_back(a.second);
        v = subscript(v, std::move(indices));
      }
      continue;
    }
    r.need(".");
    auto method = r.next().text;
    if (r.is("["))
      r.need("[");
    if (v.kind == V::Object || v.kind == V::Instance)
      require(v.env, "no members on " + v.name);
    if ((v.kind == V::Object || v.kind == V::Instance) &&
        v.env->vars.contains(method)) {
      v = select(v, method);
      continue;
    }
    if (optionalFields.contains(v.ty) &&
        optionalFields.at(v.ty).contains(method)) {
      V opt(V::Option);
      for (auto &[key, _] : layouts.at(v.ty))
        if (key == method)
          opt.items.push_back(select(v, method));
      v = std::move(opt);
      continue;
    }
    if (cacheContext && method == "supportsAcquireBFast" &&
        v.name == "manager") {
      auto args = arguments(s, r.need("("));
      require(args.size() == 2, "invalid supportsAcquireBFast arguments");
      v = hw(cacheCall(method, {args[0].second.ref(), args[1].second.ref()}),
             "U1");
      continue;
    }
    if (method == "done" && v.kind == V::Object && v.name == "edge" &&
        global.vars.contains("firstlastHelper")) {
      auto args = arguments(s, r.need("("));
      require(args.size() == 1, "expected channel in edge.done");
      auto channel = args.front().second;
      auto valid = select(channel, "valid");
      if (std::any_of(layouts.at(channel.ty).begin(),
                      layouts.at(channel.ty).end(),
                      [](const auto &field) { return field.first == "ready"; }))
        valid = binary("&&", select(channel, "ready"), valid);
      auto result = call(global.vars.at("firstlastHelper"),
                         {{"", select(channel, "bits")}, {"", valid}});
      require(result.kind == V::List && result.items.size() == 4,
              "invalid firstlastHelper result");
      v = result.items[2];
      continue;
    }
    if (method == "copy" && v.kind == V::Object) {
      auto *d = product(v.env->outer, v.name);
      require(d, "copy requires a case class");
      Args args;
      auto supplied = arguments(s, r.need("("));
      auto params = split(d->constructor);
      size_t pos = 0;
      for (auto param : params) {
        Reader field{param};
        field.take("override");
        field.take("private");
        field.take("val");
        field.take("var");
        auto name = ident(field.next().text);
        if (pos < supplied.size() && supplied[pos].first.empty()) {
          args.emplace_back(name, supplied[pos++].second);
          continue;
        }
        if (std::none_of(
                supplied.begin() + pos, supplied.end(),
                [&](const auto &entry) { return entry.first == name; }))
          args.emplace_back(name, select(v, name));
      }
      for (; pos < supplied.size(); ++pos) {
        require(!supplied[pos].first.empty(),
                "extra positional argument to copy");
        args.push_back(supplied[pos]);
      }
      v = construct(v.name, std::move(args), v.env->outer);
      continue;
    }
    if (method == "decode" && decoder && v.ty == "IntCtrlSigs") {
      auto args = arguments(s, r.need("("));
      require(args.size() == 2 && args.back().second.name == "decode_table",
              "invalid decoder operands");
      decoder(args[0].second, v);
      continue;
    }
    if (method == "isOneOf") {
      auto args = arguments(s, r.need("("));
      V result = lit(0);
      for (auto &[_, item] : args)
        result = binary("||", result, binary("===", v, item));
      v = result;
      continue;
    }
    if (method == "value" && v.kind == V::Pattern) {
      v = v.i;
      continue;
    }
    if (method == "option") {
      auto expr = r.is("{") ? r.need("{") : r.need("(");
      V opt(V::Option);
      if (v.truth())
        opt.items.push_back(evaluate(s, expr));
      v = opt;
      continue;
    }
    if (method == "asInstanceOf") {
      require(v.kind == V::Object || bundleScopes.contains(v.ty),
              "unregistered cast target " + v.ty);
      continue;
    }
    if (method == "sextTo") {
      auto n = evaluate(s, r.need("(")).count();
      int w = widthOf(v);
      require(n >= w, "sextTo narrowing");
      if (n > w) {
        auto sign = slice(v, w - 1, w - 1);
        v = joinBits(primitive("Fill", {n - w, sign}, ""), v);
      }
      continue;
    }
    if (method == "W") {
      v.count();
      continue;
    }
    if (method == "U" || method == "B" || method == "S") {
      int w = r.is("(") ? evaluate(s, r.need("(")).count() : 0;
      if (method == "B")
        v.truth();
      if (v.kind == V::Wide) {
        require(method == "U" && (!w || w >= 64),
                "invalid BigInt hardware literal");
        auto width = to_string(w ? w : 64);
        v = hw(v.name + ".U(" + width + ".W)", "U" + width);
      } else
        v = lit(v.host(), w, method == "S");
      v.unforcedLiteral = !w && method != "B";
      continue;
    }
    if (v.kind == V::Memory && (method == "read" || method == "write")) {
      auto args = arguments(s, r.need("("));
      bool write = method == "write";
      require(args.size() >= (write ? 2u : 1u) &&
                  args.size() <= (write ? 3u : 2u),
              "invalid memory " + method + " arity");
      for (auto &[name, value] : args)
        require(name.empty(), "memory calls require positional arguments");
      auto addr = args[0].second;
      if (addr.kind == V::Int)
        addr = lit(addr.host());
      require(addr.ty.starts_with("U"), "expected UInt memory address");
      auto prefix =
          sourceNames && !module().prefix.empty() ? module().prefix + "_" : "";
      require(!clock.empty(), "memory port needs a clock");
      auto addressWidth = width(v.i);
      if (v.i == 1)
        addr = lit(0);
      else if (inferred(addr))
        addr =
            slice(binary("|", addr, lit(0, addressWidth)), addressWidth - 1, 0);
      else if (widthOf(addr) > addressWidth)
        addr = slice(addr, addressWidth - 1, 0);
      auto portName = !write && r.code.empty() && !bindName.empty()
                          ? bindName
                          : prefix + "MPORT";
      if (!write && args.size() == 2) {
        auto enable = args[1].second;
        require(widthOf(enable) == 1, "expected Bool read enable");
        auto wire =
            define("_" + prefix + "WIRE", "Wire(" + addr.ty + ")", addr.ty);
        connect(wire, V(V::Unit, "DontCare"));
        emit("when (" + enable.ref() + ") {");
        connect(wire, addr);
        addr = wire;
      }
      auto port = define(portName,
                         "memPort(" + v.name + ", " + method + ", " +
                             addr.ref() + ", " + clock + ")",
                         v.ty);
      if (write) {
        auto value = args[1].second;
        if (args.size() == 3) {
          auto mask = items(args[2].second);
          require(vectorType(port.ty) && port.ty == value.ty &&
                      length(port.ty) == int(mask.size()),
                  "wmask length or data type mismatch");
          for (size_t j = 0; j < mask.size(); ++j) {
            require(widthOf(mask[j]) == 1, "wmask expects Bool lanes");
            emit("when (" + mask[j].ref() + ") {");
            connect(subscript(port, {int(j)}), subscript(value, {int(j)}));
            emit("}");
          }
        } else
          connect(port, value);
        v = {};
      } else {
        if (args.size() == 2)
          emit("}");
        v = port;
      }
      continue;
    }
    if (method == "grouped") {
      auto size = evaluate(s, r.need("(")).count();
      require(size > 0, "grouped requires positive size");
      vector<V> groups;
      if (v.kind == V::List || vectorType(v.ty)) {
        auto values = items(v);
        for (size_t j = 0; j < values.size(); j += size)
          groups.push_back(
              list({values.begin() + j,
                    values.begin() + std::min(j + size, values.size())}));
      } else {
        int n = widthOf(v);
        for (int j = 0; j < n; j += size)
          groups.push_back(slice(v, std::min(n, j + size) - 1, j));
      }
      v = list(std::move(groups));
      continue;
    }
    if (tileBoundary && method == "decodeCoreInterrupts" && v.name == "outer") {
      auto args = arguments(s, r.need("("));
      require(args.size() == 1, "expected interrupt port");
      Module m(program, *module().cls);
      rocketInterrupts(m, *tileTree, *tileBoundary, args[0].second.ref());
      return {};
    }
    if (tileBoundary && method == "findSafe" && v.name == "manager") {
      auto a = evaluate(s, r.need("("));
      require(widthOf(a) < 63, "unsupported TileLink address width");
      vector<V> hits;
      auto regions = tileBoundary->regions;
      std::sort(regions.begin(), regions.end(),
                [](const auto &x, const auto &y) { return x.base < y.base; });
      for (auto &region : regions) {
        auto address = binary("^", a, lit(region.base));
        auto matches =
            binary("&", address,
                   lit((~region.mask) & ((uint64_t(1) << widthOf(a)) - 1)));
        hits.push_back(binary("===", matches, lit(0)));
      }
      v = list(std::move(hits));
      continue;
    }
    if (tileBoundary && method == "fastProperty" && v.name == "manager") {
      auto args = split(r.need("("));
      require(args.size() == 3, "invalid fastProperty");
      auto test = lambda(s, args[1]);
      auto project = lambda(s, args[2]);
      bool ok = true;
      for (auto &region : tileBoundary->regions) {
        V param(V::Object, "manager");
        param.env = scope(nullptr);
        param.env->vars["supportsGet"] = region.get.max > 0;
        ok &= call(test, {{"", param}}).truth();
      }
      require(ok, "PTW manager without Get");
      v = call(project, {{"", int(ok)}});
      continue;
    }
    if (tileBoundary && method == "asBool" && v.name == "TransferSizes") {
      v = evaluate(s, r.need("("));
      continue;
    }
    if (method == "bitSet") {
      auto a = arguments(s, r.need("("));
      require(a.size() == 2, "bitSet index and value required");
      auto m = binary("<<", lit(1), a[0].second);
      auto yes = binary("|", v, m);
      auto neg = [&](V value) { return op("not", {value}, value.ty); };
      auto no = neg(binary("|", neg(v), m));
      v = mux(a[1].second, yes, no);
      continue;
    }
    if (icacheBoundary && method == "supportsGetFast" && v.name == "manager") {
      auto a = arguments(s, r.need("("));
      require(a.size() == 2, "invalid Get arguments");
      auto address = a[0].second, size = a[1].second;
      auto hit = lit(0);
      for (auto &region : icacheBoundary->regions)
        if (region.get.max) {
          auto lo = binary("<=", lit(width(region.get.min)), size);
          auto high = binary("<=", size, lit(width(region.get.max)));
          auto aligned = binary("^", address, lit(region.base));
          auto mask = lit(~region.mask &
                          ((uint64_t(1) << icacheBoundary->addressBits) - 1));
          auto matches = binary("===", binary("&", aligned, mask), lit(0));
          hit =
              binary("||", hit, binary("&&", binary("&&", lo, high), matches));
        }
      v = hit;
      continue;
    }
    if (method == "log2" && v.kind == V::Int) {
      v = primitive("log2Ceil", {v}, "");
      continue;
    }
    if (method == "toInt" || method == "toBigInt") {
      if (v.kind == V::Real) {
        require(v.decimal >= -0x1p63 && v.decimal < 0x1p63,
                "conversion out of range");
        v = int64_t(v.decimal);
      } else
        v.host();
      continue;
    }
    if (method == "log2") {
      v = primitive("log2Ceil", {v}, "");
      continue;
    }
    if (method == "getWidth") {
      v = widthOf(v);
      continue;
    }
    if (method == "cloneType") {
      v = v.asType();
      continue;
    }
    if (method == "asUInt") {
      v = asUInt(v);
      continue;
    }
    if (method == "zext") {
      require(v.ty.starts_with("U"), "expected unsigned data");
      v = op("cvt", {v}, "S" + to_string(widthOf(v) + 1));
      continue;
    }
    if (method == "asSInt") {
      if (!v.ty.starts_with("S"))
        v = op("asSInt", {v}, inferred(v) ? "S" : "S" + to_string(widthOf(v)));
      continue;
    }
    if (method == "asBool") {
      require(widthOf(v) == 1, "asBool needs 1 bit");
      v = asUInt(v);
      continue;
    }
    if (method == "asBools") {
      if (sourceNames && v.uintLiteral) {
        auto n = uint64_t(v.i);
        vector<V> bits;
        for (int j = 0; j < widthOf(v); ++j)
          bits.push_back(lit(j < 64 ? (n >> j) & 1 : 0));
        v = list(std::move(bits));
      } else
        v = list(items(v));
      continue;
    }
    if (method == "asTypeOf") {
      auto t = evaluate(s, r.need("(")).asType();
      auto out = primitive("Wire", {t}, r.code.empty() ? bindName : "");
      auto src = asUInt(v);
      int w = widthOf(t);
      if (sourceNames && linkedConnections && layouts.contains(t.ty)) {
        auto packed = primitive("Wire", {data(bits(w))}, "");
        connect(packed, src);
        src = packed;
      }
      if (!inferred(src) && widthOf(src) < w)
        src = op("pad", {src}, bits(w), {w});
      int offset = 0;
      auto unpack = [&](auto &self, V target) -> void {
        if (vectorType(target.ty)) {
          for (auto &x : items(target))
            self(self, x);
          return;
        }
        if (layouts.contains(target.ty)) {
          auto &fields = layouts.at(target.ty);
          for (auto it = fields.rbegin(); it != fields.rend(); ++it)
            self(self, select(target, it->first));
          return;
        }
        int n = widthOf(target);
        auto field = slice(src, offset + n - 1, offset);
        if (target.ty.starts_with("S"))
          field = op("asSInt", {field}, target.ty);
        connect(target, field);
        offset += n;
      };
      unpack(unpack, out);
      v = out;
      continue;
    }
    if (method == "orR" || method == "andR" || method == "xorR") {
      if (v.kind == V::List) {
        if (v.items.empty()) {
          v = lit(int(method == "andR"));
          continue;
        }
        // Rocket's Seq[Bool] extension reduces the sequence left to
        // right, whereas Bits.orR is a reduction on a packed bit vector.
        if (std::all_of(v.items.begin(), v.items.end(),
                        [](const V &x) { return x.ty == "U1"; })) {
          auto value = v.items.front();
          for (size_t j = 1; j < v.items.size(); ++j)
            value = binary(method == "orR"    ? "||"
                           : method == "andR" ? "&&"
                                              : "^",
                           value, v.items[j]);
          v = value;
          continue;
        }
        v = asUInt(v);
      }
      v = op(method == "orR"    ? "orr"
             : method == "andR" ? "andr"
                                : "xorr",
             {v}, "U1");
      continue;
    }
    if (method == "extract") {
      auto args = arguments(s, r.need("("));
      require(args.size() == 2, "extract arity");
      auto hi = args[0].second.host();
      auto lo = args[1].second.count();
      require(hi >= lo - 1 && hi < 65536, "invalid extract");
      v = hi == lo - 1 ? lit(0) : slice(v, hi, lo);
      continue;
    }
    if (method == "pad") {
      auto w = evaluate(s, r.need("(")).count();
      if (inferred(v) || w > widthOf(v))
        v = op("pad", {v}, v.ty.substr(0, 1) + to_string(w), {w});
      continue;
    }
    if (v.kind == V::List && (v.name == "to" || v.name == "until") &&
        (method == "step" || method == "start" || method == "end")) {
      v = method == "step"    ? int64_t(v.decimal)
          : method == "start" ? v.i
                              : std::stoll(v.ty);
      continue;
    }
    if (method == "fire") {
      if (layouts.contains(v.ty) &&
          std::none_of(
              layouts.at(v.ty).begin(), layouts.at(v.ty).end(),
              [](const auto &field) { return field.first == "ready"; })) {
        v = select(v, "valid");
        continue;
      }
      auto ready = select(v, "ready");
      v = binary("&&", ready, select(v, "valid"));
      continue;
    }
    if (method == "getOrElse" && v.kind == V::List && v.name == "Map") {
      auto args = split(r.need("("));
      require(args.size() == 2, "Map.getOrElse arity");
      auto key = evaluate(s, args[0]).host();
      auto it =
          std::find_if(v.items.begin(), v.items.end(), [&](const V &entry) {
            return entry.items.at(0).host() == key;
          });
      v = it == v.items.end() ? evaluate(s, args[1]) : V(it->items.at(1));
      continue;
    }
    if (method == "get" || method == "getOrElse") {
      require(v.kind == V::Option, "expected Option before " + method);
      auto fallback = method == "getOrElse" ? r.need("(") : Code{};
      require(!v.items.empty() || !fallback.empty(), "get on None");
      v = v.items.empty() ? evaluate(s, fallback) : V(v.items.at(0));
      continue;
    }
    if (method.size() > 1 && method.front() == '_' &&
        method.find_first_not_of("0123456789", 1) == string::npos &&
        v.kind == V::List) {
      auto index = number(method.substr(1));
      require(index > 0 && size_t(index) <= v.items.size(),
              "tuple selector outside bounds");
      v = V(v.items.at(index - 1));
      continue;
    }
    if (collections.contains(method) &&
        (v.kind == V::List || v.kind == V::Option || vectorType(v.ty) ||
         mixed.contains(v.ty))) {
      v = collection(s, v, method, r);
      continue;
    }
    if (method == "apply" && r.is("("))
      continue;
    v = select(v, method);
  }
}

V Interpreter::statement(Scope *s, Code code) {
  Reader r{code};
  while (r.take("private") || r.take("protected") || r.take("override") ||
         r.take("final")) {
    if (r.is("["))
      r.need("[");
  }
  r.take("implicit");
  if (r.take("@")) {
    r.need("deprecated");
    r.need("(");
    if (!r.code.empty())
      return statement(s, r.code);
    return {};
  }
  if (r.take("import")) {
    auto name = r.next().text;
    r.need(".");
    while (r.code.size() >= 3 && r.code[1].text == ".") {
      name = r.next().text;
      r.need(".");
    }
    auto obj = lookup(s, name);
    require(obj.kind == V::Object, "expected object import");
    if (r.take("_"))
      for (auto &[key, v] : obj.env->vars)
        s->vars[key] = v;
    else {
      auto key = r.next().text;
      s->vars[key] = select(obj, key);
    }
    r.done();
    return {};
  }
  if (r.is("val") || r.is("var")) {
    bool mut = r.next().text == "var";
    auto name = r.next().text;
    auto eq = find(r.code, "=");
    if (eq == r.code.size()) {
      require(s->lookup(name), "unbound abstract member " + name);
      return {};
    }
    if (eq && r.code[0].text != ":")
      reject("invalid value declaration " + name);
    auto rhs = r.code.subspan(eq + 1);
    if (name == "(") {
      auto start = circuit ? module().pending.size() : 0;
      auto value = evaluate(s, rhs);
      if (nestNames && circuit && value.kind == V::List) {
        auto keys = split(code[1].args);
        for (size_t j = 0; j < keys.size() && j < value.items.size(); ++j)
          if (!keys[j].empty() && keys[j][0].text != "_")
            module().suggest(value.items[j], start, keys[j][0].text);
      }
      pattern(s, code.subspan(1, 1), value);
      return {};
    }
    if (name == "decode_table" && decoder) {
      require(!rhs.empty() && rhs[0].text == "{", "expected decode table");
      s->vars[name] = V(V::Object, name);
      return {};
    }
    ident(name);
    auto x = named(s, rhs, name);
    if (s->bundle && (x.kind == V::Data ||
                      (x.kind == V::Option &&
                       (x.items.empty() || x.items.front().kind == V::Data))))
      s->fields.emplace_back(name, x);
    if (mut)
      s->mutableVars.insert(name);
    s->vars[name] = std::move(x);
    return {};
  }
  if (r.take("for")) {
    auto group = r.is("{") ? r.need("{") : r.need("(");
    bool yield = r.take("yield");
    bool braces = r.is("{");
    auto body = braces ? r.need("{") : r.code;
    if (braces)
      r.done();
    vector<V> outputs;
    auto loop = [&](auto &self, Scope *outer, Code gens) -> void {
      if (gens.empty()) {
        auto v = block(outer, body);
        if (yield)
          outputs.push_back(v);
        return;
      }
      auto end = find(gens, ";");
      // In braced comprehensions, newlines separate adjacent generators.
      for (size_t j = 1; j + 1 < end; ++j)
        if (gens[j + 1].text == "<-" && gens[j].line > gens[j - 1].line) {
          end = j;
          break;
        }
      auto part = gens.first(end);
      auto arrow = find(part, "<-");
      require(arrow > 0 && arrow < part.size(), "invalid for binding");
      auto condition = find(part, "if");
      require(condition > arrow, "invalid generator guard");
      auto sequence =
          evaluate(outer, part.subspan(arrow + 1, condition - arrow - 1));
      for (auto &item : items(sequence)) {
        auto *iteration = scope(outer);
        pattern(iteration, part.first(arrow), item);
        if (condition < part.size() &&
            !evaluate(iteration, part.subspan(condition + 1)).truth())
          continue;
        self(self, iteration,
             gens.subspan(end + (end < gens.size() && gens[end].text == ";")));
      }
    };
    loop(loop, s, group);
    return yield ? list(std::move(outputs)) : V{};
  }
  if (r.take("when")) {
    int levels = 0;
    for (;;) {
      auto pred = evaluate(s, r.need("("));
      require(widthOf(pred) == 1, "when needs Bool");
      emit("when (" + pred.ref() + ") {");
      ++levels;
      block(scope(s), r.need("{"));
      if (!r.take("."))
        break;
      emit("} else {");
      if (r.take("elsewhen"))
        continue;
      r.need("otherwise");
      block(scope(s), r.need("{"));
      break;
    }
    r.done();
    while (levels--)
      emit("}");
    return {};
  }
  if (r.take("printf")) {
    auto args = arguments(s, r.need("("));
    r.done();
    require(!args.empty() && args[0].second.kind == V::Text,
            "printf format string");
    require(!clock.empty() && !reset.empty(),
            "verification requires clock and reset");
    auto active = binary(
        "===",
        asUInt(reset == "reset" ? lookup(s, "reset") : hw(reset, "Reset")),
        lit(0));
    emit("when (" + active.ref() + ") {");
    string msg = "printf(" + clock + ", \"" + args[0].second.name + "\"";
    for (size_t j = 1; j < args.size(); ++j)
      msg += ", " + args[j].second.ref();
    define("printf", msg + ")", "U1");
    emit("}");
    return {};
  }
  if (r.is("assert") || r.is("require")) {
    bool assertion = r.next().text == "assert";
    auto args = split(r.need("("));
    r.done();
    require(!args.empty() && args.size() <= 2, "assertion arity");
    auto pred = evaluate(s, args[0]);
    if (pred.kind == V::Int && pred.truth())
      return {};
    string msg = "\"\"";
    if (args.size() == 2) {
      auto arg = args[1];
      if (!assertion && arg.size() == 2 && arg[0].text == "s")
        arg = arg.subspan(1);
      require(arg.size() == 1 && arg.front().text.starts_with('"'),
              "unsupported assertion message");
      msg = arg.front().text;
    }
    if (pred.kind == V::Int) {
      require(pred.truth(), "failed Scala requirement " + msg);
      return {};
    }
    require(assertion && widthOf(pred) == 1, "require needs a host predicate");
    require(!clock.empty() && !reset.empty(),
            "verification requires clock and reset");
    auto active = binary(
        "===",
        asUInt(reset == "reset" ? lookup(s, "reset") : hw(reset, "Reset")),
        lit(0));
    emit("when (" + active.ref() + ") {");
    if (!sourceLabel.empty()) {
      auto where = code.front().line;
      auto line = sources.at(labelFile).lines.at(where - 1);
      string text = "Assertion failed";
      if (args.size() > 1)
        text += ": " + msg.substr(1, msg.size() - 2);
      text += "\\n    at " + sourceLabel + ":" + to_string(where) + " " +
              line.substr(line.find_first_not_of(" \t")) + "\\n";
      auto failed = binary("===", pred, lit(0));
      emit("when (" + failed.ref() + ") {");
      define("printf", "printf(" + clock + ", \"" + text + "\")", "U1");
      emit("}");
      msg = "\"\"";
    }
    define("assert", "assert(" + clock + ", " + pred.ref() + ", " + msg + ")",
           "U1");
    emit("}");
    return {};
  }
  if (r.is("if"))
    return evaluate(s, r.code);
  if (code.size() > 3 && code[1].text == "(" && code[2].text == "=") {
    auto a = lookup(s, code.front().text);
    require(a.kind == V::List && a.name == "Array",
            "update of immutable collection");
    auto offset = evaluate(s, code[1].args).count();
    require(size_t(offset) < arrays.at(a.i).size(), "Array index out of range");
    auto value = evaluate(s, code.subspan(3));
    arrays.at(a.i)[offset] = value;
    return {};
  }
  if (code.size() > 2 && code[1].text == "+=") {
    auto name = code.front().text;
    auto *owner = s->lookup(name);
    require(owner && owner->vars.at(name).name == "ArrayBuffer",
            "expected mutable ArrayBuffer");
    auto &xs = owner->vars.at(name).items;
    require(xs.size() < 65536, "array buffer too large");
    xs.push_back(evaluate(s, code.subspan(2)));
    return {};
  }
  if (code.size() > 2 && code[1].text == "=") {
    auto name = code[0].text;
    auto target = s->lookup(name);
    require(target && target->mutableVars.contains(name),
            "assignment to unbound or immutable " + name);
    target->vars[name] = evaluate(s, code.subspan(2));
    return {};
  }
  for (string key : {":=", "<>"}) {
    auto i = find(code, key);
    if (i < code.size()) {
      auto dest = evaluate(s, code.first(i));
      // AffectsChiselPrefix changes a member's emitted name. Statements
      // inside its methods still take their prefix from the lexical LHS.
      auto prefix = i == 1 && dest.name.ends_with("_" + code.front().text)
                        ? code.front().text
                        : dest.name;
      // A Seq assignment to a Vec connects its elements individually.
      if (vectorType(dest.ty))
        prefix.clear();
      else if (nestNames && prefix.ends_with(']') &&
               prefix.find('[') != string::npos)
        prefix.resize(prefix.find('['));
      auto src = named(s, code.subspan(i + 1), prefix, true);
      if (key == "<>" && diplomacy) {
        // Signal direction inside a bundle is relative to its node. Normalize
        // once at the outer connection, before recursing into child fields.
        for (auto *v : {&dest, &src})
          if (auto edge = edgeInputs.find(rootName(*v));
              edge != edgeInputs.end())
            v->flip ^= edge->second;
        if (edgeInputs.contains(rootName(dest)) &&
            edgeInputs.contains(rootName(src)))
          require(dest.flip != src.flip, "invalid diplomatic bulk direction");
      }
      connect(dest, src, key == "<>");
      return {};
    }
  }
  return evaluate(s, code);
}

BlockPlan Interpreter::prepareBlock(Code body, const Decl *owner) {
  BlockPlan plan;
  // Scala local methods may be called before their textual definitions.
  while (!body.empty()) {
    auto code = statementOf(body);
    Reader r{code};
    while (r.take("private") || r.take("protected") || r.take("override") ||
           r.take("final")) {
      if (r.is("["))
        r.need("[");
    }
    bool product = r.take("case");
    if (r.is("class")) {
      plan.locals.push_back(parseDecl(r.code, owner ? owner->path : "local"));
      plan.locals.back().product = product;
      continue;
    }
    bool lazy = r.take("lazy");
    if (lazy)
      r.need("val");
    else if (!r.take("def")) {
      plan.work.push_back(code);
      continue;
    }
    auto id = ident(r.next().text);
    Method fn{id, lazy, find(code, "override") < code.size(), {}, {}};
    if (r.is("["))
      r.need("[");
    while (r.is("("))
      fn.groups.push_back(r.need("("));
    if (r.take(":")) {
      auto n = find(r.code, "=");
      if (n == r.code.size())
        continue;
      r.code = r.code.subspan(n);
    }
    r.need("=");
    fn.expr = r.code;
    require(!fn.expr.empty(), "missing body for " + id);
    plan.methods.push_back(std::move(fn));
  }
  return plan;
}
V Interpreter::block(Scope *s, Code body, const Decl *owner,
                     Initializers *defer) {
  BlockPlan scanned;
  auto *plan = owner ? owner->plan : nullptr;
  if (!plan)
    scanned = prepareBlock(body, owner);
  const auto &prepared = plan ? plan->block : scanned;
  for (const auto &d : prepared.locals)
    require(localClasses[s].emplace(d.name, d).second,
            "duplicate local class " + d.name);
  for (const auto &method : prepared.methods) {
    const auto &id = method.name;
    V fn(V::Function, id);
    fn.lazy = method.lazy;
    fn.env = s;
    fn.groups = method.groups;
    fn.expr = method.expr;
    if (s->vars.contains(id) && s->vars.at(id).kind == V::Function &&
        method.overrides) {
      if (!s->vars.contains("super")) {
        V parent(V::Object, "super");
        parent.env = scope(nullptr);
        s->vars["super"] = parent;
      }
      s->vars.at("super").env->vars[id] = s->vars.at(id);
    } else if (s->vars.contains(id) && s->vars.at(id).kind == V::Function &&
               !fn.groups.empty()) {
      auto old = s->vars.at(id);
      fn.items = std::move(old.items);
      if (!old.groups.empty())
        fn.items.push_back(std::move(old));
    }
    s->vars[id] = fn;
  }
  if (defer) {
    if (plan)
      defer->emplace_back(owner, prepared.work);
    else
      defer->emplace_back(owner, std::move(scanned.work));
    return {};
  }
  return statements(s, prepared.work);
}
V Interpreter::statements(Scope *s, const vector<Code> &work) {
  V result;
  for (auto c : work) {
    try {
      result = statement(s, c);
    } catch (const std::exception &e) {
      throw std::runtime_error("line " + to_string(c.front().line) + " (" +
                               c.front().text + "): " + e.what());
    }
  }
  return result;
}
#include "module_ir.inc"
} // namespace

void compileModuleGenerator(const vector<fs::path> &files, const string &top,
                            const fs::path &out) {
  require(!files.empty(), "expected Scala source files");
  Program p;
  Interpreter i(p);
  for (const auto &file : files)
    i.read(file);
  require(i.classes.contains(top) && i.classes.at(top).kind == "class",
          "unknown top module " + top);
  ModuleWriter writer{i};
  library_ir::put(writer.data, top);
  writer.count(i.classes.size() + i.objects.size());
  for (auto *table : {&i.classes, &i.objects})
    for (const auto &[name, decl] : *table)
      try {
        writer.declaration(decl);
      } catch (const std::exception &ex) {
        reject(decl.path + " (" + name + ") " + ex.what());
      }
  std::ofstream file(out, std::ios::binary);
  file.exceptions(std::ios::failbit | std::ios::badbit);
  file.write(writer.data.data(), writer.data.size());
  file.close();
}

string moduleGeneratorSignature(const fs::path &artifact) {
  ModuleReader reader(artifact);
  Program p;
  Interpreter i(p);
  reader.load(i);
  string result = "{\"top\":\"" + p.top + "\",\"parameters\":[";
  for (const auto &f : i.classes.at(p.top).plan->formals) {
    if (result.back() != '[')
      result += ',';
    result += "{\"name\":\"" + f.name +
              "\",\"type\":" + displayExpression(f.type) + ",\"required\":";
    if (f.fallback.empty())
      result += "true";
    else
      result += "false,\"default\":" + displayExpression(f.fallback);
    result += '}';
  }
  return result + "]}";
}

Program runModuleGenerator(const fs::path &artifact,
                           const map<string, int> &params,
                           const map<string, vector<int64_t>> &sequences) {
  ModuleReader reader(artifact);
  Program p;
  Interpreter i(p);
  reader.load(i);
  i.strictInputs = true;
  i.inputs(params, sequences);
  i.instantiate(p.top, {}, true);
  if (!i.unusedInputs.empty())
    reject("unknown or unused parameter " + i.unusedInputs.begin()->second);
  return p;
}

Program interpret(const vector<fs::path> &files, const string &top,
                  const std::map<string, int> &params,
                  const std::map<string, vector<int64_t>> &sequences) {
  Program p;
  Interpreter i(p);
  require(!files.empty(), "expected Scala source files");
  i.program.top = ident(top);
  i.program.annotations = "[]";
  for (auto &file : files)
    i.read(file);
  i.inputs(params, sequences);
  i.instantiate(top, {}, true);
  return p;
}
void elab::elaborateApplications(Program &p, const fs::path &file,
                                 const Env &params,
                                 const vector<Application> &sites,
                                 const std::set<string> &types) {
  Interpreter i(p);
  i.sourceNames = i.linkedConnections = i.sourceApplications = true;
  if (!sites.empty())
    i.recordPrefix = sites.front().name + "_";
  i.sourceLabel = file.filename().string();
  i.import({});
  for (auto &type : types)
    i.typeLinks[type] = type;
  i.read(file);
  auto host = [&](auto &self, const Val &v) -> V {
    if (v.kind == Val::Int)
      return V(v.n);
    if (v.kind == Val::Label)
      return V(V::Text, v.name);
    if (v.kind == Val::None)
      return V(V::Option);
    if (v.kind == Val::Type)
      return data(v.name);
    if (v.kind == Val::Product) {
      V obj(V::Object, v.name);
      obj.env = i.scope(nullptr);
      for (auto &[key, item] : v.fields)
        obj.env->vars[key] = self(self, item);
      return obj;
    }
    require(v.kind == Val::List,
            "hardware cannot cross the constructor boundary");
    vector<V> items;
    for (auto &item : v.seq)
      items.push_back(self(self, item));
    return list(std::move(items));
  };
  for (auto &[key, v] : params)
    i.global.vars[key] = host(host, v);
  for (const auto &site : sites) {
    auto args = i.arguments(&i.global, site.args);
    i.instantiate(site.name, std::move(args), true);
  }
}

void buildInterpreted(Program &p, const vector<fs::path> &files,
                      const string &top, const map<string, int> &params,
                      const map<string, string> &modules) {
  Interpreter i(p);
  i.import(modules);
  for (auto &file : files)
    i.read(file);
  i.inputs(params);
  i.instantiate(ident(top), {}, true);
}
void buildTemplates(Program &p, const fs::path &file, const string &name,
                    const vector<LinkedClass> &instances,
                    const vector<fs::path> &dependencies,
                    bool splitMemoryWrites) {
  Interpreter i(p);
  i.linkedConnections = i.sourceNames = true;
  if (instances.empty())
    return;
  i.splitMemoryWrites = splitMemoryWrites;
  i.import({});
  for (auto &dependency : dependencies)
    i.read(dependency);
  i.read(file);
  for (auto &instance : instances) {
    Args args;
    for (auto &value : instance.arguments) {
      if (auto n = std::get_if<int>(&value))
        args.emplace_back("", V(*n));
      else {
        auto &ty = std::get<string>(value);
        (void)parseType(ty, p.bundles);
        args.emplace_back("", data(ty));
      }
    }
    auto next = variant(name, i.variants[name] + 1);
    i.aliases[next] = instance.key;
    auto child = i.instantiate(name, std::move(args), true);
    if (child.ty != instance.key) {
      // Distinct call sites can become identical after editing a parameter.
      // Reuse this invocation's elaboration under both exported symbols.
      auto &alias = p.classes[instance.key];
      require(alias.ports.empty() && alias.body.empty(),
              "duplicate linked class " + instance.key);
      alias = p.classes.at(child.ty);
      alias.name = alias.base = instance.key;
      if (auto it = p.directives.find(child.ty); it != p.directives.end())
        p.directives[instance.key] = it->second;
    }
  }
}

string interpretIO(Program &p, const fs::path &file, const string &top,
                   const map<string, int> &params, const set<string> &imports) {
  Interpreter i(p);
  i.recordPrefix = ident(top) + "_";
  i.read(file);
  for (const auto &name : imports)
    i.typeLinks[name] = name;
  i.inputs(params);
  auto body = i.classes.at(top).body;
  Reader port{statementOf(body)};
  for (auto word : {"val", "io", "=", "IO"})
    port.need(word);
  auto type = i.evaluate(&i.global, port.need("("));
  port.done();
  require(type.kind == V::Data && p.bundles.contains(type.ty),
          "expected a Chisel Bundle in " + top + ".io");
  return type.ty;
}

void buildLinked(Program &p, const fs::path &file, const string &top,
                 const map<string, int> &params, const LinkContext &links) {
  buildLinked(p, file, top, params, links, {});
}

void buildLinked(Program &p, const fs::path &file, const string &top,
                 const map<string, int> &params, const LinkContext &links,
                 const std::map<string, vector<LinkedClass>> &families) {
  buildLinkedCache(p, file, top, params, links, families, nullptr);
}
void buildLinkedCache(Program &p, const fs::path &file, const string &top,
                      const std::map<string, int> &params,
                      const LinkContext &links,
                      const std::map<string, vector<LinkedClass>> &families,
                      const CacheContext *context) {
  Interpreter i(p);
  i.cacheContext = context;
  auto bind = [&](const auto &table, auto &dest) {
    for (auto &[name, spec] : table) {
      dest[name] = spec.key;
      i.linkedArguments[name] = [&spec](const Args &args) {
        if (args.size() != spec.arguments.size())
          return false;
        for (size_t j = 0; j < args.size(); ++j) {
          if (!args[j].first.empty())
            return false;
          auto &a = args[j].second;
          if (auto n = std::get_if<int>(&spec.arguments[j])) {
            if (a.kind != V::Int || a.host() != *n)
              return false;
          } else if (a.kind != V::Data ||
                     a.ty != std::get<string>(spec.arguments[j]))
            return false;
        }
        return true;
      };
    }
  };
  i.linkedConnections = true;
  i.sourceNames = links.sourceNames;
  if (links.sourceLocations) {
    i.labelFile = links.dependencies.size();
    i.sourceLabel = file.filename().string();
  }
  // Parallel linked roots import the same set of initial layouts. Avoid
  // assigning the same record name to different anonymous bundles.
  i.recordPrefix = ident(top) + "_";
  i.optionalFields = links.optionalFields;
  i.importedTraits = links.traits;
  for (auto &key : links.implicits) {
    V object(V::Object, key);
    object.env = i.scope(nullptr);
    i.global.vars[key] = object;
  }
  bind(links.types, i.typeLinks);
  map<string, string> modules;
  bind(links.modules, modules);
  if (!families.empty()) {
    i.families = &families;
    i.sourceApplications = true;
    for (const auto &[_, sites] : families)
      for (const auto &site : sites)
        modules.emplace(site.key, site.key);
  }
  i.import(modules);
  for (auto &f : links.dependencies)
    i.read(f);
  if (!links.symbol.empty())
    i.aliases[top] = links.symbol;
  i.nestNames = links.sourceNames && !links.symbol.empty();
  if (!links.symbol.empty())
    i.recordPrefix = links.symbol + "_";
  i.read(file);
  auto &mainSource = i.sources.back().root;
  auto all = params;
  for (auto &[name, _] : links.text)
    require(all.emplace(name, 0).second,
            "conflicting linked parameter " + name);
  i.inputs(all);
  for (auto &[name, text] : links.text) {
    auto *env = &i.global;
    size_t start = 0;
    for (;;) {
      auto end = name.find('.', start);
      auto &v = env->vars.at(name.substr(start, end - start));
      if (end == string::npos) {
        v = V(V::Text, text);
        break;
      }
      require(v.env, "expected text parameter scope");
      env = v.env;
      start = end + 1;
    }
  }
  map<fs::path, Code> methodFiles;
  for (auto &method : links.methods) {
    if (!methodFiles.contains(method.file)) {
      auto &root = i.sources.emplace_back(method.file).root;
      operators(root);
      methodFiles.emplace(method.file, root);
    }
    auto body = classBody(methodFiles.at(method.file), method.owner);
    bool found = false;
    for (size_t j = 0; j + 1 < body.size(); ++j) {
      if ((body[j].text != "def" && body[j].text != "val") ||
          body[j + 1].text != method.name)
        continue;
      require(!found, "ambiguous source method " + method.name);
      auto code = body.subspan(j);
      auto *owner = &i.global;
      if (i.typeLinks.contains(method.owner)) {
        auto &type = i.typeLinks.at(method.owner);
        if (!i.bundleScopes.contains(type))
          i.bundleScopes[type] = i.scope(&i.global);
        owner = i.bundleScopes.at(type);
      }
      i.block(owner, statementOf(code));
      auto &fn = owner->vars.at(method.name);
      if (method.etaExpand && fn.groups.empty())
        fn.groups.emplace_back();
      found = true;
    }
    require(found, "missing source method " + method.name);
  }
  // Only imports backed by a declaration in this source set supply
  // wildcard values. Other packages are handled by the primitive table.
  if (!links.dependencies.empty()) {
    auto &code = mainSource;
    for (size_t n = 0; n + 3 < code.size(); ++n) {
      if (code[n].text != "import")
        continue;
      size_t j = n + 1;
      while (j + 2 < code.size() && code[j + 1].text == "." &&
             code[j + 2].text != "_")
        j += 2;
      if (j + 2 < code.size() && i.objects.contains(code[j].text) &&
          code[j + 1].text == "." && code[j + 2].text == "_")
        i.statement(&i.global, Code(code).subspan(n, j + 3 - n));
    }
  }
  i.instantiate(ident(top), {}, true);
}

// Import only the overloads used by the negotiated TileLink client.
static void importUIntToOH1(Interpreter &i) {
  auto body = i.objects.at("util").body;
  for (size_t j = 0; j + 1 < body.size(); ++j)
    if (body[j].text == "def" && body[j + 1].text == "UIntToOH1") {
      auto rest = body.subspan(j);
      i.block(&i.global, statementOf(rest));
    }
  i.objects.erase("util");
}
void interpretDiplomacyBody(Module &m, const fs::path &file,
                            const string &outer, const string &impl,
                            const map<string, BoundNode> &nodes) {
  interpretDiplomacyBody(m, file, outer, impl, nodes, {});
}

void interpretDiplomacyBody(Module &m, const fs::path &file,
                            const string &outer, const string &impl,
                            const map<string, BoundNode> &nodes,
                            const DiplomacyContext &context) {
  interpretDiplomacyBody(m, file, outer, impl, nodes, context, {});
}
void interpretDiplomacyBody(Module &m, const fs::path &file,
                            const string &outer, const string &impl,
                            const map<string, BoundNode> &nodes,
                            const DiplomacyContext &context,
                            const map<string, vector<int>> &unusedSources) {
  Interpreter i(m.program);
  i.nestNames = !unusedSources.empty();
  i.diplomacy = &context;
  i.families = &context.modules;
  i.linkedConnections = i.sourceNames = true;
  map<string, string> imports;
  for (const auto &[_, family] : context.modules)
    for (const auto &site : family)
      imports.emplace(site.key, site.key);
  i.import(imports);
  for (auto &path : context.sources)
    i.read(path);
  i.read(file);
  Circuit instance{&m.cls, i.scope(nullptr), {}, {}, {}, {}};
  i.circuit = &instance;
  for (auto &line : m.cls.body)
    if (line.starts_with("val "))
      instance.used.insert(line.substr(4, line.find(' ', 4) - 4));

  // Use the same dotted-path parameter binding as a top-level constructor.
  // Each edge gets a distinct lexical object, even for repeated wire types.
  auto *env = i.scope(&i.global);
  for (auto &[key, binding] : context.values) {
    Args args;
    for (auto &arg : binding.arguments) {
      if (auto n = std::get_if<int>(&arg))
        args.emplace_back("", V(*n));
      else
        args.emplace_back("", data(std::get<string>(arg)));
    }
    env->vars[ident(key)] = i.construct(binding.key, std::move(args));
  }
  map<string, int> params;
  for (const auto &[key, node] : nodes) {
    auto *body = i.scope(nullptr);
    auto bind = [&](const string &dir, const vector<BoundEdge> &edges) {
      vector<V> values;
      for (const auto &edge : edges) {
        auto id = "edge" + to_string(i.global.vars.size());
        V metadata(V::Object, id);
        metadata.env = i.scope(&i.global);
        if (unusedSources.contains(edge.wire)) {
          auto *client = i.scope(nullptr);
          vector<V> ids;
          for (auto id : unusedSources.at(edge.wire))
            ids.emplace_back(id);
          client->vars["unusedSources"] = list(std::move(ids));
          auto &value = metadata.env->vars["client"];
          value = V(V::Object, "client");
          value.env = client;
          auto code = i.classes.at("TLEdge").body;
          set<string> need{"size",    "hasData", "staticHasData",
                           "corrupt", "data",    "mask"};
          for (size_t j = 0; j + 1 < code.size() && !need.empty(); ++j) {
            if (code[j].text != "def" || !need.erase(code[j + 1].text))
              continue;
            auto rest = code.subspan(j);
            i.block(metadata.env, statementOf(rest));
          }
          require(need.empty(), "incomplete TLEdge source");
        }
        i.global.vars.emplace(id, metadata);
        for (auto &[path, value] : edge.params)
          params.emplace(id + "." + path, value);
        (void)parseType(edge.type, m.program.bundles);
        auto wire = hw(edge.wire, edge.type);
        require(i.edgeInputs.emplace(wire.name, dir == "in").second,
                "duplicate diplomatic wire " + wire.name);
        if (dir == "out")
          instance.ports->vars[wire.name] = wire;
        values.push_back(list({wire, metadata}));
      }
      body->vars[dir] = list(std::move(values));
    };
    bind("in", node.in);
    bind("out", node.out);
    auto &obj = env->vars[ident(key)];
    obj = V(V::Object, key);
    obj.env = body;
  }
  if (!unusedSources.empty())
    importUIntToOH1(i);
  i.inputs(params);
  auto code = i.classes.at(outer).body;
  while (!code.empty()) {
    auto decl = statementOf(code);
    if (decl.size() >= 2 && decl[0].text == "class" && decl[1].text == impl) {
      auto d = i.parseDecl(decl, file.string());
      i.block(env, d.body, &d);
      instance.resolveNames(m.program);
      return;
    }
  }
  reject("missing implementation " + outer + "." + impl);
}

void buildShuttleICache(Program &p, const Tree &tree, const Boundary &b,
                        const Value &tile, int randomWidth) {
  // The implementation receives outer.icacheParams and masterNode.out.
  // Evaluate the unmodified LazyModuleImp with the negotiated D and A
  // channels and bind its random generator through the Chisel PRNG API.
  auto &edge = b.from("frontend.masterNode");
  auto &ic = tile.at("icache");
  auto &core = tile.at("core");
  auto sets = ic.at("nSets").asInt(), ways = ic.at("nWays").asInt();
  auto block = ic.at("blockBytes").asInt();
  auto off = width(block), idx = width(sets), tag = off + idx;
  require(edge.beatBytes == unsigned(ic.at("fetchBytes").asInt()) &&
              !edge.hasBCE && tag <= 12,
          "unsupported ICache geometry");
  Interpreter i(p);
  DiplomacyContext ctx;
  i.diplomacy = &ctx;
  i.sourceNames = i.linkedConnections = i.nestNames = true;
  i.recordPrefix = "ShuttleICache_";
  i.aliases["ShuttleICacheModule"] = "ShuttleICache";
  i.importedTraits.insert("HasL1ICacheParameters");
  i.import({{"MaxPeriodFibonacciLFSR", "MaxPeriodFibonacciLFSR"}});
  i.expectedArgs["MaxPeriodFibonacciLFSR"] = {randomWidth};
  for (auto file : {"util/Misc.scala", "tilelink/Edges.scala",
                    "tilelink/Bundles.scala", "util/package.scala"})
    i.read(tree.rocket / file);
  i.labelFile = i.sources.size();
  i.sourceLabel = "ICache.scala";
  i.read(tree.shuttle() / "ifu/ICache.scala");
  importUIntToOH1(i);
  map<string, int> params{
      {"outer.icacheParams.fetchBytes", ic.at("fetchBytes").asInt()},
      {"outer.icacheParams.latency", ic.at("latency").asInt()},
      {"outer.icacheParams.prefetch", ic.at("prefetch").asBool()},
      {"vaddrBits", 12 + core.at("pgLevels").asInt() * 9},
      {"paddrBits", int(edge.addressBits)},
      {"nSets", sets},
      {"nWays", ways},
      {"pgIdxBits", 12},
      {"idxBits", idx},
      {"blockOffBits", off},
      {"pgUntagBits", tag},
      {"untagBits", tag},
      {"tagBits", int(edge.addressBits) - tag},
      {"usingVM", core.at("useVM").asBool()},
      {"isDM", ways == 1},
      {"cacheBlockBytes", block},
      {"lgCacheBlockBytes", off},
      {"edge.bundle", int(edge.dataBits)},
      {"edge.manager.minLatency", int(edge.minLatency)},
      {"edge.manager.beatBytes", int(edge.beatBytes)},
      {"edge.maxTransfer", int(edge.maxTransfer)},
      {"edge.maxLgSize", width(edge.maxTransfer)}};
  for (auto f : {"Arithmetic", "Logical", "PutFull", "PutPartial", "Get",
                 "Hint", "AcquireT", "AcquireB"})
    params[string("edge.manager.anySupport") + f] = 0;
  for (auto &r : b.regions) {
    params["edge.manager.anySupportGet"] |= r.get.max > 0;
    params["edge.manager.anySupportPutFull"] |= r.putFull.max > 0;
    params["edge.manager.anySupportPutPartial"] |= r.putPartial.max > 0;
    params["edge.manager.anySupportAcquireT"] |= r.acquireT.max > 0;
    params["edge.manager.anySupportAcquireB"] |= r.acquireB.max > 0;
  }
  i.inputs(params);
  auto metadata = i.global.vars.at("edge");
  metadata.env->outer = &i.global;
  for (string owner : {"TLEdge", "TLEdgeOut"}) {
    auto code = i.classes.at(owner).body;
    set<string> need = owner == "TLEdge"
                           ? set<string>{"size", "hasData",   "staticHasData",
                                         "mask", "numBeats1", "firstlastHelper",
                                         "count"}
                           : set<string>{"Get"};
    for (size_t j = 0; j + 1 < code.size(); ++j) {
      auto name = code[j + 1].text;
      if (code[j].text != "def" || !need.contains(name))
        continue;
      // Include both count(bits, fire) and count(x: DecoupledIO).
      if (name != "count" ||
          (j + 2 < code.size() &&
           find(code[j + 2].args, "DecoupledIO") < code[j + 2].args.size()))
        need.erase(name);
      auto rest = code.subspan(j);
      i.block(metadata.env, statementOf(rest));
    }
    require(need.empty(), "incomplete Instruction TileLink edge methods");
  }
  i.typeLinks["TLBundleA"] = "TLBundleA";
  i.linkedArguments["TLBundleA"] = [&](const Args &a) {
    return a.size() == 1 && a.front().second.host() == edge.dataBits;
  };
  require(b.addressBits < 63, "unsupported address range for fast Get");
  i.icacheBoundary = &b;
  auto outer = i.global.vars.at("outer");
  auto &master = outer.env->vars["masterNode"];
  master = V(V::Object, "masterNode");
  master.env = i.scope(nullptr);
  auto wire = hw("masterNodeOut", "Bus_" + edge.shortName());
  master.env->vars["out"] = list({list({wire, metadata})});
  for (char ch : string("BCE"))
    ctx.zeroDefaults[wire.name + "." + char(ch - 'A' + 'a')] =
        "Decoupled_TLBundle" + string(1, ch) + "_" + edge.shortName();
  record(p, "ShuttleICacheAuto", {"master_out: " + wire.ty});
  i.beforeRoot = [&](Scope *) {
    i.primitive("IO", {data("ShuttleICacheAuto")}, "auto");
    auto &m = i.module();
    m.ports->vars[wire.name] = wire;
    Module module(p, *m.cls);
    module.wire(wire.name, wire.ty);
    module.assign("auto.master_out", wire.name);
  };
  i.instantiate("ShuttleICacheModule", {}, true);
  p.classes.at("ShuttleICache").base = "ShuttleICache";
}

void buildShuttleTile(Program &p, const Tree &tree, const Boundary &b,
                      const Value &tile) {
  auto m = buildShuttleBoundary(p, tree, b, tile);
  Interpreter i(p);
  i.sourceNames = i.linkedConnections = i.nestNames = true;
  i.import({{"ShuttleCore", "ShuttleCore"},
            {"ShuttleFrontend", "ShuttleFrontend"},
            {"ShuttleDCache", "ShuttleDCache"},
            {"PTW", "PTW"},
            {"ShuttleDCacheArbiter", "ShuttleDCacheArbiter"}});
  auto file = tree.shuttle() / "common/Tile.scala";
  i.read(file);
  Scala src(readSource(file));
  src.seek("val nPTWPorts = ");
  int ports = program_detail::integer(src.next());
  src.expect("+ roccs.map(_.nPTWPorts).sum");
  src.seek("val sgtcmXbar = LazyModule(new TLXbar())");
  require(ports == 2 && tile.at("traceParams").type == "None",
          "unsupported Shuttle PTW or trace parameters");
  i.inputs({{"outer.nPTWPorts", ports},
            {"outer.usingPTW", tile.at("core").at("useVM").asBool()}});
  i.expectedArgs["ShuttleDCacheArbiter"] = {2};
  i.expectedArgs["PTW"] = {ports};
  i.typeLinks["ShuttleDCacheIO"] = "ShuttleDCacheIO";
  i.typeLinks["TLBPTWIO"] = "TLBPTWIO";
  auto outer = i.global.vars.at("outer");
  i.linkedArguments["ShuttleCore"] = [&](const Args &args) {
    return args.size() == 2 && args[0].second.env == outer.env &&
           args[1].second.name == "edge";
  };
  auto object = [&](const string &name) {
    V v(V::Object, name);
    v.env = i.scope(nullptr);
    return v;
  };
  i.global.vars["TransferSizes"] = object("TransferSizes");
  auto &fields = outer.env->vars;
  fields["p"] = V(V::Params, "p");
  fields["vector_unit"] = V(V::Option);
  fields["roccs"] = list({});
  fields["shuttleParams"] = object("shuttleParams");
  fields["shuttleParams"].env->vars["traceParams"] = V(V::Option);
  auto edge = object("edge");
  edge.env->vars["manager"] = object("manager");
  Circuit instance{&m.cls, i.scope(nullptr), {}, {}, {}, {}};
  i.circuit = &instance;
  for (auto &line : m.cls.body)
    if (line.starts_with("val "))
      instance.used.insert(line.substr(4, line.find(' ', 4) - 4));
  for (string name : {"frontend", "dcache"}) {
    string child = name == "dcache" ? "ShuttleDCache" : "ShuttleFrontend";
    auto obj = object(name);
    V port(V::Instance, name, child);
    port.env = i.childPorts.at(child);
    instance.instances.insert(name);
    if (name == "dcache") {
      port.env->vars["edge"] = edge;
      auto node = object("node"), edges = object("edges");
      edges.env->vars["out"] = list({edge});
      node.env->vars["edges"] = edges;
      obj.env->vars["node"] = node;
    }
    obj.env->vars["module"] = port;
    fields[name] = obj;
  }
  for (auto &[node, path, ty] : vector<std::tuple<string, string, string>>{
           {"traceSourceNode", "traceSourceNodeOut", "TraceBundle"},
           {"traceAuxSinkNode", "traceAuxSinkNodeIn", "TraceAux"},
           {"hartIdSinkNode", "hartIdSinkNodeIn", bits(b.hartIdBits)}}) {
    auto obj = object(node);
    obj.env->vars["bundle"] = hw(path, ty);
    fields[node] = obj;
  }
  i.tileBoundary = &b;
  i.tileTree = &tree;
  auto *scope = i.scope(&i.global);
  auto &d = i.classes.at("ShuttleTileModuleImp");
  i.block(scope, d.body, &d);
  instance.resolveNames(p);
}

void rocketFrontendClasses(set<string> &keys, const Boundary &) {
  keys.insert({"IBuf", "BTB", "ShiftQueue", "Frontend"});
}

static void rocketParameters(Interpreter &i, const Tree &t, const Value &tile) {
  const auto &core = tile.at("core"), &ic = tile.at("icache"),
             &dc = tile.at("dcache");
  require(tile.type == "RocketTileParams" &&
              tile.at("btb").type == "BTBParams" &&
              !core.at("clockGate").asBool() &&
              core.at("fpu").type == "FPUParams" &&
              core.at("mulDiv").type == "MulDivParams" &&
              dc.at("scratch").type == "None",
          "unsupported Rocket front-end configuration");
  auto r = t.rocket / "rocket", u = t.rocket / "util";

  for (auto &file : {"IBuf", "BTB", "RVC", "Frontend", "RocketCore", "Consts",
                     "package", "Instructions", "Instructions32", "TLB"})
    i.read(r / (string(file) + ".scala"));
  i.read(t.rocket / "tile/CustomCSRs.scala");
  i.read(u / "Replacement.scala");
  i.read(u / "ShiftQueue.scala");
  int xLen = core.at("xLen").asInt();
  int inst = core.at("instBits").asInt(),
      fetchBytes = ic.at("fetchBytes").asInt();
  int va = 12 + core.at("pgLevels").asInt() * (xLen == 32 ? 10 : 9);
  int nSets = ic.at("nTLBSets").asInt(), ways = ic.at("nTLBWays").asInt(),
      sectors = ic.at("nTLBBasePageSectors").asInt(),
      superpages = ic.at("nTLBSuperpages").asInt();
  i.expectedArgs["TLB"] = {1,    width(fetchBytes), nSets,
                           ways, sectors,           superpages};
  Scala coreSource(readSource(r / "RocketCore.scala"));
  coreSource.seek("val haveFSDirty =");
  bool dirty = coreSource.take("true");
  if (!dirty)
    coreSource.expect("false");
  i.inputs({{"xLen", xLen},
            {"fLen", core.at("fpu").at("fLen").asInt()},
            {"usingCompressed", core.at("useCompressed").asBool()},
            {"usingBTB", 1},
            {"coreInstBits", inst},
            {"coreInstBytes", inst / 8},
            {"fetchWidth", core.at("fetchWidth").asInt()},
            {"retireWidth", core.at("retireWidth").asInt()},
            {"decodeWidth", core.at("decodeWidth").asInt()},
            {"vaddrBits", va},
            {"vaddrBitsExtended", va + 1},
            {"CacheBlockBytes", ic.at("blockBytes").asInt()},
            {"fetchBytes", fetchBytes},
            {"nTLBSets", nSets},
            {"nTLBWays", ways},
            {"asIdBits", 0},
            {"tileParams.icache.get.fetchBytes", fetchBytes},
            {"tileParams.icache.get.nSets", ic.at("nSets").asInt()},
            {"tileParams.icache.get.prefetch", ic.at("prefetch").asBool()},
            {"tileParams.icache.get.nTLBBasePageSectors", sectors},
            {"tileParams.icache.get.nTLBSuperpages", superpages},
            {"tileParams.dcache.get.clockGate", dc.at("clockGate").asBool()},
            {"tileParams.core.fastLoadWord", core.at("fastLoadWord").asBool()},
            {"tileParams.core.fastLoadByte", core.at("fastLoadByte").asBool()},
            {"tileParams.core.clockGate", core.at("clockGate").asBool()},
            {"tileParams.core.haveFSDirty", dirty},
            {"tileParams.core.branchPredictionModeCSR",
             core.at("branchPredictionModeCSR").asBool()},
            {"tileParams.core.mvendorid", core.at("mvendorid").asInt()},
            {"tileParams.core.mimpid", core.at("mimpid").asInt()},
            {"tileParams.core.mulDiv.get.mulUnroll",
             core.at("mulDiv").at("mulUnroll").asInt()}});
  auto &root = i.global.vars.at("tileParams").env->vars;
  root.at("dcache").items.at(0).env->vars["scratch"] = V(V::Option);
  Args args;
  for (auto &[key, value] : tile.at("btb").fields) {
    if (key == "updatesOutOfOrder")
      args.emplace_back(key, value.asBool());
    else
      args.emplace_back(key, value.asInt());
  }
  root["btb"] =
      i.primitive("Some", {i.construct("BTBParams", std::move(args))}, "");
}
void buildShuttleFrontend(Program &p, const Tree &t, const Boundary &b,
                          const Value &tile) {
  Interpreter i(p);
  i.import({{"ShuttleICache", "ShuttleICache"},
            {"TLB", "ITLB"},
            {"ShuttleBTB", "ShuttleBTB"},
            {"RVCExpander", "RVCExpander"},
            {"ShuttleFetchBuffer", "ShuttleFetchBuffer"}});
  auto &core = tile.at("core");
  auto &ic = tile.at("icache");
  auto fetchBytes = ic.at("fetchBytes").asInt();
  int nSets = ic.at("nTLBSets").asInt(), ways = ic.at("nTLBWays").asInt(),
      sectors = ic.at("nTLBBasePageSectors").asInt(),
      superpages = ic.at("nTLBSuperpages").asInt();
  i.expectedArgs["TLB"] = {1,    width(fetchBytes), nSets,
                           ways, sectors,           superpages};
  i.read(t.rocket / "rocket/TLB.scala");
  i.read(t.rocket / "rocket/Instructions.scala");
  i.read(t.shuttle() / "common/Consts.scala");
  i.read(t.shuttle() / "ifu/Frontend.scala");
  i.importedTraits = {"HasL1ICacheParameters", "HasCoreParameters"};
  i.sourceNames = i.linkedConnections = i.nestNames = true;
  i.recordPrefix = "ShuttleFrontend_";
  i.aliases["ShuttleFrontendModule"] = "ShuttleFrontend";
  for (auto type :
       {"ShuttleFrontendIO", "TLBPTWIO", "TLBResp", "ShuttleFetchBundle"})
    i.typeLinks[type] = type;
  i.inputs({{"tileParams.btb.get.nRAS", tile.at("btb").at("nRAS").asInt()},
            {"tileParams.icache.get.fetchBytes", fetchBytes},
            {"vaddrBitsExtended", 13 + core.at("pgLevels").asInt() * 9},
            {"paddrBits", int(b.addressBits)},
            {"fetchWidth", core.at("fetchWidth").asInt()},
            {"fetchBytes", fetchBytes},
            {"coreInstBytes", core.at("instBits").asInt() / 8},
            {"nTLBSets", nSets},
            {"nTLBWays", ways}});
  auto *methods = i.scope(&i.global);
  auto code = classBody(
      i.sources.emplace_back(t.rocket / "rocket/BTB.scala").root, "BHTResp");
  for (size_t n = 0; n + 1 < code.size(); ++n)
    if (code[n].text == "def" && code[n + 1].text == "taken") {
      auto rest = code.subspan(n);
      i.block(methods, statementOf(rest));
    }
  i.bundleScopes["BHTResp"] = methods;
  auto &root = i.global.vars.at("tileParams").env->vars;
  i.beforeRoot = [&](Scope *env) {
    auto cache = i.build("ShuttleICache", {}, "icache");
    auto cachePort = i.select(i.select(cache, "auto"), "master_out");
    auto autoType = i.recordType(
        {{"icache_master_out", data(cachePort.ty)},
         {"reset_vector_sink_in", data(bits(b.resetVectorBits), true)}});
    auto port = i.primitive("IO", {autoType}, "auto");
    i.connect(i.select(port, "icache_master_out"), cachePort, true);
    auto reset = i.select(port, "reset_vector_sink_in");
    auto host = [&](map<string, V> fields) {
      V obj(V::Object);
      obj.env = i.scope(nullptr);
      obj.env->vars = std::move(fields);
      return obj;
    };
    auto outer =
        host({{"p", V(V::Params, "p")},
              {"icache", host({{"module", cache}})},
              {"icacheParams", root.at("icache").items.at(0)},
              {"resetVectorSinkNode", host({{"bundle", reset}})},
              {"masterNode",
               host({{"edges",
                      host({{"out", list({V(V::Object, "TLEdgeOut")})}})}})}});
    i.global.vars["outer"] = outer;
    env->vars["outer"] = outer;
  };
  i.instantiate("ShuttleFrontendModule", {}, true);
  p.classes.at("ShuttleFrontend").base = "ShuttleFrontend";
}

void buildRocketFrontend(Program &p, const Tree &t, const Boundary &b,
                         const Value &tile) {
  Interpreter i(p);
  i.import(
      {{"RVCExpander", "RVCExpander"}, {"TLB", "ITLB"}, {"ICache", "ICache"}});
  i.aliases["FrontendModule"] = "Frontend";
  i.typeLinks = {{"TLBPTWIO", "TLBPTWIO"},
                 {"ICacheErrors", "RocketICacheErrors"}};
  rocketParameters(i, t, tile);
  auto &root = i.global.vars.at("tileParams").env->vars;
  i.instantiate("IBuf", {}, true);
  // Import the negotiated lazy-module endpoints before evaluating the original
  // FrontendModule. Port fields and widths come from the linked children.
  i.beforeRoot = [&](Scope *env) {
    auto cache = i.build("ICache", {}, "icache");
    auto cachePort = i.select(i.select(cache, "auto"), "master_out");
    auto autoType = i.recordType(
        {{"icache_master_out", data(cachePort.ty)},
         {"reset_vector_sink_in", data(bits(b.resetVectorBits), true)}});
    auto port = i.primitive("IO", {autoType}, "auto");
    i.connect(i.select(port, "icache_master_out"), cachePort, true);
    auto reset = i.select(port, "reset_vector_sink_in");
    auto host = [&](map<string, V> fields) {
      V obj(V::Object);
      obj.env = i.scope(nullptr);
      obj.env->vars = std::move(fields);
      return obj;
    };
    auto outer =
        host({{"p", V(V::Params, "p")},
              {"icache", host({{"module", cache}})},
              {"icacheParams", root.at("icache").items.at(0)},
              {"resetVectorSinkNode", host({{"bundle", reset}})},
              {"masterNode",
               host({{"edges",
                      host({{"out", list({V(V::Object, "TLEdgeOut")})}})}})}});
    i.global.vars["outer"] = outer;
    env->vars["outer"] = outer;
    auto csr = i.construct("RocketCustomCSRs", {});
    auto ptw = i.typeLinks.at("TLBPTWIO");
    auto linked = i.select(hw("ptw", ptw), "customCSRs");
    require(p.bundles.at(linked.ty).encoded == p.bundles.at(csr.ty).encoded,
            "Rocket CSR port mismatch");
    i.bundleScopes[linked.ty] = i.bundleScopes.at(csr.ty);
  };
  i.global.vars["outer"] = V(V::Object, "outer");
  i.instantiate("FrontendModule", {}, true);
  auto exportType = [&](const string &alias, const V &v) {
    require(p.bundles.emplace(alias, p.bundles.at(v.ty)).second,
            "duplicate Rocket front-end type " + alias);
  };
  auto front = i.childPorts.at("Frontend")->vars.at("io");
  exportType("RocketFrontendBundle", front);
  exportType("RocketFrontendIO", i.select(front, "cpu"));
  exportType("RocketIBufIO", i.childPorts.at("IBuf")->vars.at("io"));
}

void buildRocketCore(Program &p, const Tree &t, const Boundary &b,
                     const Value &tile) {
  Interpreter i(p);
  const auto &core = tile.at("core"), &dc = tile.at("dcache");
  require(core.at("vector").type == "None" &&
              core.at("debugROB").type == "None" &&
              dc.at("dataECC").type == "None" &&
              tile.at("beuAddr").type == "None" &&
              !core.at("useHypervisor").asBool() &&
              core.at("nPerfCounters").asInt() == 0,
          "unsupported Rocket core configuration");
  map<string, string> children = {{"IBuf", "IBuf"},
                                  {"CSRFile", "CSRFile"},
                                  {"BreakpointUnit", "BreakpointUnit"},
                                  {"MulDiv", "MulDiv"},
                                  {"Arbiter", "Arbiter3_LLWB"}};
  if (core.at("haveSimTimeout").asBool())
    children["PlusArgTimeout"] = "PlusArgTimeout";
  i.import(children);
  rocketParameters(i, t, tile);
  for (auto &file : {"CSR", "ALU", "Events", "AMOALU"})
    i.read(t.rocket / "rocket" / (string(file) + ".scala"));
  i.read(t.rocket / "util/CoreMonitor.scala");
  i.read(t.rocket / "util/Misc.scala");
  i.read(t.rocket / "tile/LazyRoCC.scala");
  auto &root = i.global.vars.at("tileParams").env->vars;
  auto &coreParams = root.at("core").env->vars;
  int xLen = core.at("xLen").asInt(),
      nBreakpoints = core.at("nBreakpoints").asInt();
  require(core.at("mulDiv").at("mulUnroll").asInt() != xLen,
          "pipelined multiplier");
  for (auto key : {"useZba", "useZbs", "useRVE", "useHypervisor",
                   "enableTraceCoreIngress", "haveSimTimeout"})
    coreParams[key] = core.at(key).asBool();
  Scala base(readSource(t.rocket / "tile/Core.scala"));
  base.seek("def dcacheReqTagBits: Int =");
  coreParams["dcacheReqTagBits"] = number(base.next());
  base.seek("val enableCommitLog =");
  bool commit = base.take("true");
  if (!commit)
    base.expect("false");
  Scala pipeline(readSource(t.rocket / "rocket/RocketCore.scala"));
  pipeline.seek("val lgPauseCycles =");
  coreParams["lgPauseCycles"] = number(pipeline.next());
  coreParams["debugROB"] = V(V::Option);
  coreParams["fpu"] = i.primitive("Some", {1}, "");
  root.at("dcache").items.at(0).env->vars["dataECC"] = V(V::Option);
  auto &globals = i.global.vars;
  globals["coreParams"] = root.at("core");
  globals["coreDataBytes"] = xLen / 8;
  globals["coreDataBits"] = xLen;
  globals["enableCommitLog"] = commit;
  globals["nBreakpoints"] = nBreakpoints;
  globals["usingAtomics"] = core.at("useAtomics").asBool();
  globals["usingMulDiv"] = 1;
  globals["usingVM"] = core.at("useVM").asBool();
  globals["usingHypervisor"] = 0;
  globals["usingRoCC"] = 0;
  globals["usingVector"] = 0;
  globals["usingFPU"] = 1;
  globals["minFLen"] = core.at("fpu").at("minFLen").asInt();
  globals["hypervisorExtraAddrBits"] = 0;
  auto host = [&](map<string, V> fields) {
    V obj(V::Object);
    obj.env = i.scope(nullptr);
    obj.env->vars = std::move(fields);
    return obj;
  };
  bool flush = false;
  for (auto &region : b.regions)
    flush |= region.acquireB.max > 0 && region.executable &&
             region.kind == "UNCACHED";
  globals["tile"] = host({{"roccCSRs", list({})},
                          {"rocketParams", host({{"beuAddr", V(V::Option)}})},
                          {"dcache", host({{"flushOnFenceI", flush}})}});
  auto csr = i.construct("RocketCustomCSRs", {});
  auto linked = i.select(hw("ptw", "TLBPTWIO"), "customCSRs");
  require(p.bundles.at(linked.ty).encoded == p.bundles.at(csr.ty).encoded,
          "Rocket CSR port mismatch");
  i.bundleScopes[linked.ty] = i.bundleScopes.at(csr.ty);
  V custom(V::Object, "RocketCustomCSRs");
  custom.env = i.bundleScopes.at(csr.ty);
  coreParams["customCSRs"] = custom;

  // Specialized Scala lowering of the ALU owns its definition. Evaluate the
  // same abstract Scala IO declaration here for the parent-side references.
  auto alu = i.lookup(&i.global, "ALU");
  globals.insert(alu.env->vars.begin(), alu.env->vars.end());
  i.instantiate("AbstractALU", {});
  i.childPorts["RocketALU"] = i.childPorts.at("AbstractALU");
  i.links["ALU"] = "RocketALU";
  p.classes.erase("AbstractALU");
  i.typeLinks["IntCtrlSigs"] = "IntCtrlSigs";
  // HasRocketCoreIO and the decode table are elaborated by their source
  // readers. Optional ports absent in this configuration still have a Scala
  // value (None), but do not appear in the flattened child ABI.
  i.importedTraits.insert("HasRocketCoreIO");
  i.missingPaths = {"io.vector", "csr.io.vector", "io.dmem.req.bits.idx"};
  i.expectedArgs["BreakpointUnit"] = {nBreakpoints};
  i.linkedArguments["Arbiter"] = [&](const Args &a) {
    return a.size() == 2 &&
           p.bundles.at(a[0].second.ty).encoded ==
               p.bundles.at("LLWB").encoded &&
           a[1].second.count() == 3;
  };
  i.linkedArguments["CSRFile"] = [&](const Args &a) {
    return a.size() == 4 && a[0].second.name == "EventSets" &&
           a[1].second.items.size() == 4 && a[2].second.kind == V::List &&
           a[2].second.items.empty() && !a[3].second.truth();
  };
  i.linkedArguments["MulDiv"] = [&](const Args &a) {
    return a.size() == 2 &&
           a[0].second.env == coreParams.at("mulDiv").items.at(0).env &&
           a[1].first == "width" && a[1].second.count() == xLen;
  };
  i.beforeRoot = [&](Scope *s) {
    s->vars["io"] = i.primitive("IO", {data("RocketCoreIO")}, "io");
  };
  // The original .decode call dispatches to DecodeLogic's native PLA
  // minimizer. It reads the enabled decode-table mixins in RocketCore.scala.
  i.decoder = [&](const V &inst, const V &dest) {
    Module module(p, "Rocket", "Rocket", "io", "RocketCoreIO");
    rocketDecode(module, t, tile, inst.ref(), dest.ref());
  };
  i.instantiate("Rocket", {}, true);
  native::expandPLA(p.classes.at("Rocket").body);
}
} // namespace native::upstream
