// A source evaluator for CDE configuration fragments. Only the selected
// Config classes, demanded case bodies and their constructor defaults execute.
#include "config.h"
#include "diplomacy.h"
#include "../native/library_ir.h"
#include <algorithm>
#include <bit>
#include <cctype>
#include <charconv>
#include <deque>
#include <fstream>
#include <limits>
#include <set>
#include <span>
#include <stdexcept>
#include <utility>

namespace meta {
using std::string;
using std::string_view;
using std::vector;
using std::filesystem::path;

namespace {
[[noreturn]] void fail(const string &s) {
  throw std::runtime_error("native Config: " + s);
}

void appendQuoted(string &out, string_view s) {
  out += '"';
  for (unsigned char c : s) {
    if (c == '\\' || c == '"')
      out += '\\';
    if (c < 32)
      fail("control character in string");
    out += char(c);
  }
  out += '"';
}
} // namespace

Value::Value(std::string name) : type(std::move(name)) {}
Value Value::integer(int n) {
  Value v("Int");
  v.number = n;
  return v;
}
Value Value::boolean(bool b) {
  Value v("Boolean");
  v.number = b;
  return v;
}
Value Value::string(std::string s) {
  Value v("String");
  v.text = std::move(s);
  return v;
}
int Value::asInt() const {
  if (type != "Int")
    fail("expected Int, got " + type);
  return number;
}
bool Value::asBool() const {
  if (type != "Boolean")
    fail("expected Boolean, got " + type);
  return number;
}
const std::string &Value::asString() const {
  if (type != "String")
    fail("expected String, got " + type);
  return text;
}
const Value &Value::at(const std::string &key) const {
  auto it = fields.find(key);
  if (it == fields.end())
    fail("no member " + type + "." + key);
  return it->second;
}
std::string Value::json() const {
  std::string out;
  appendJson(out);
  return out;
}

// Each hart's complete CDE tree is serialized for configuration checks and
// reporting. Write nested products directly to the same buffer, avoiding an
// allocation and copy per subtree at every level of the hierarchy.
void Value::appendJson(std::string &out) const {
  if (type == "Int")
    out += std::to_string(number);
  else if (type == "Boolean")
    out += number ? "true" : "false";
  else if (type == "String")
    appendQuoted(out, text);
  else if (type == "Seq") {
    out += '[';
    const auto begin = out.size();
    for (auto &v : items) {
      if (out.size() != begin)
        out += ',';
      v.appendJson(out);
    }
    out += ']';
  } else {
    out += "{\"type\":";
    appendQuoted(out, type);
    for (auto &[key, v] : fields) {
      out += ',';
      appendQuoted(out, key);
      out += ':';
      v.appendJson(out);
    }
    out += '}';
  }
}

namespace {
// Group balanced delimiters during lexing. Token slices then refer directly
// to the source definition, including nested argument lists and lambda bodies.
struct Token {
  string name;
  int line;
  vector<Token> children;
};
using Slice = std::span<const Token>;
using Env = std::map<string, Value>;
using ValueList = vector<Value>;
using V = Value;

struct Lexer {
  string_view rest;
  int line = 1;
  char get() {
    if (rest.empty())
      fail("unexpected end of file");
    char c = rest.front();
    rest.remove_prefix(1);
    if (c == '\n')
      ++line;
    return c;
  }
  bool take(string_view text) {
    if (!rest.starts_with(text))
      return false;
    rest.remove_prefix(text.size());
    return true;
  }
  vector<Token> group(char end = 0, int depth = 0) {
    if (depth > 256)
      fail("too many nested delimiters");
    vector<Token> result;
    while (!rest.empty()) {
      if (take("//")) {
        while (!rest.empty() && get() != '\n') {
        }
        continue;
      }
      if (take("/*")) {
        int n = 1;
        while (n) {
          if (take("/*"))
            ++n;
          else if (take("*/"))
            --n;
          else
            get();
        }
        continue;
      }
      int start = line;
      auto text = rest;
      char c = get();
      if (std::isspace(static_cast<unsigned char>(c)))
        continue;
      if (end && c == end)
        return result;
      if (c == ')' || c == ']' || c == '}')
        fail("unexpected delimiter on line " + std::to_string(line));
      if (c == '(' || c == '[' || c == '{') {
        result.push_back({string(1, c), start,
                          group(c == '('   ? ')'
                                : c == '[' ? ']'
                                           : '}',
                                depth + 1)});
        continue;
      }
      if (std::isalnum(static_cast<unsigned char>(c)) || c == '_' || c == '$') {
        while (!rest.empty() &&
               (std::isalnum(static_cast<unsigned char>(rest.front())) ||
                rest.front() == '_' || rest.front() == '$'))
          get();
      } else if (c == '"' || c == '`' || c == '\'') {
        if (c == '"' && take("\"\"")) {
          while (!take("\"\"\""))
            get();
        } else {
          for (char ch; (ch = get()) != c;)
            if (ch == '\\')
              get();
        }
      } else if (c == '=' || c == ':' || c == '+' || c == '-' || c == '<' ||
                 c == '>' || c == '!') {
        if (c == '=') {
          if (!take(">"))
            take("=");
        } else if (c == '+')
          take("+");
        else if (c == ':') {
          if (!take("="))
            take("+");
        } else
          take("=");
      }
      result.push_back(
          {string(text.substr(0, text.size() - rest.size())), start, {}});
    }
    if (end)
      fail("unclosed delimiter");
    return result;
  }
};

[[noreturn]] void bad(Slice s, const string &message) {
  fail(message + (s.empty() ? " at end of expression"
                            : " near '" + s[0].name + "' on line " +
                                  std::to_string(s[0].line)));
}

struct Reader {
  Slice rest;
  bool is(string_view n) const {
    return !rest.empty() && rest.front().name == n;
  }
  bool eat(string_view n) {
    if (!is(n))
      return false;
    rest = rest.subspan(1);
    return true;
  }
  const Token &next() {
    if (rest.empty())
      bad(rest, "missing token");
    auto &first = rest[0];
    rest = rest.subspan(1);
    return first;
  }
  void need(string_view n) {
    if (!eat(n))
      bad(rest, "expected " + string(n));
  }
  Slice group(string_view n) {
    if (!is(n))
      bad(rest, "expected " + string(n));
    return next().children;
  }
  void done() const {
    if (!rest.empty())
      bad(rest, "unexpected token");
  }
};

size_t index(Slice s, string_view what) {
  size_t i = 0;
  while (i < s.size() && s[i].name != what)
    ++i;
  return i;
}
vector<Slice> split(Slice s, string_view sep = ",") {
  vector<Slice> parts;
  while (!s.empty()) {
    size_t n = index(s, sep);
    if (!n)
      bad(s, "empty item");
    parts.push_back(s.first(n));
    if (n == s.size())
      break;
    s = s.subspan(n + 1);
  }
  return parts;
}

struct Rule {
  Slice test, body;
};
vector<Rule> cases(Slice s) {
  Reader r{s};
  vector<Rule> result;
  while (!r.rest.empty()) {
    r.need("case");
    size_t i = index(r.rest, "=>");
    if (!i || i == r.rest.size())
      bad(r.rest, "invalid case pattern");
    auto pattern = r.rest.first(i);
    r.rest = r.rest.subspan(i + 1);
    auto n = index(r.rest, "case");
    if (!n)
      bad(r.rest, "empty case");
    result.push_back({pattern, r.rest.first(n)});
    r.rest = r.rest.subspan(n);
  }
  return result;
}

struct Formal {
  string key, type;
  Slice init;
};
using Signature = vector<Formal>;
Signature signature(Slice s) {
  Signature args;
  for (auto each : split(s)) {
    Reader arg{each};
    arg.eat("val");
    string key = arg.next().name;
    arg.need(":");
    string type = arg.next().name;
    const auto e = index(arg.rest, "=");
    if (index(arg.rest.first(e), "=>") < e)
      type = "Function";
    args.push_back(
        {key, type, e == arg.rest.size() ? Slice{} : arg.rest.subspan(e + 1)});
  }
  return args;
}

struct Definition {
  Slice parameters, expression, body;
  string parent, typeArg;
};
struct Fragment {
  Env values;
  vector<Rule> rules;
  string alterType;
};
struct Closure {
  Slice function;
  Env captured;
};

// Do the equivalent of CDE's parameter view lookup from a given offset.
// Explicit views are bound lexically so renaming a closure's parameters is
// safe.
struct Evaluator {
  vector<vector<Token>> files;
  std::map<string, Definition> classes;
  std::map<string, Signature> products;
  std::map<string, Slice> derived;
  vector<Fragment> chain;
  std::deque<Closure> closures;
  Env defaults, constants;
  std::set<string> expanding;
  using Query = std::pair<size_t, string>;
  std::set<Query> active;
  std::map<Query, V> memo;
  size_t fuel = 25000000;
  size_t depth = 0;

  explicit Evaluator(const path &sources, int beat, int block, int bits);

  path boom;
  void importBoom();
  path shuttle, predictorSource;
  void importShuttle();
  void load(const path &file);
  void extend(Slice s, const Env &scope);
  void install(const string &name, Slice args, const Env &scope);
  V apply(const V &fn, const V &arg);
  void derive(V &v);
  void checkFields(const Env &values, const Signature &sig);
  V lookup(size_t from, const string &key);
  V expr(Slice s, const Env &scope);
  V block(Slice s, Env scope);
  V map(Slice fn, const ValueList &items, const Env &scope);
  V predictor(Slice s, const Env &scope);
  V construct(const string &name, Slice args, const Env &scope);
  Env bind(const Signature &formals, Slice args, const Env &scope);
  Env arguments(Slice args, const Env &scope, const Signature *sig = nullptr);
  void fill(Env &values, const Signature &formals);
};

int integer(string_view s) {
  int result;
  bool hex = s.starts_with("0x");
  if (hex)
    s.remove_prefix(2);
  const auto end = s.data() + s.size();
  const auto parsed = std::from_chars(s.data(), end, result, hex ? 16 : 10);
  if (parsed.ec != std::errc() || parsed.ptr != end)
    fail("invalid integer " + string(s));
  return result;
}

// These are the common CDE import scopes. Both the library compiler and the
// source fallback use the same lists. Each specialization still executes its
// own constructors, keys and composition order.
constexpr string_view rocketFiles[] = {
    "rocket/Configs.scala", "rocket/RocketCore.scala", "rocket/HellaCache.scala",
    "rocket/ICache.scala", "rocket/Multiplier.scala", "tile/FPU.scala",
    "tile/RocketTile.scala", "subsystem/Configs.scala",
    "subsystem/RocketSubsystem.scala"};
constexpr string_view boomFiles[] = {
    "common/config-mixins.scala", "common/parameters.scala",
    "common/consts.scala", "common/tile.scala",
    "exu/issue-units/issue-unit.scala", "ifu/fetch-target-queue.scala"};

// CDE splits different operators from the Chisel lexer. Preserve the exact
// token spelling, line and nesting expected by the configuration evaluator.
void writeConfigTree(string &out, const vector<Token> &tokens) {
  using native::library_ir::put;
  put(out, tokens.size());
  for (auto &t : tokens) {
    put(out, t.name);
    put(out, t.line);
    if (native::library_ir::closeOf(t.name))
      writeConfigTree(out, t.children);
  }
}

vector<Token> readConfigTree(native::library_ir::Reader &in, unsigned depth = 0) {
  auto n = in.number();
  if (depth > native::library_ir::maxDepth || n > in.rest.size() / 3)
    fail("invalid CDE syntax tree");
  vector<Token> tokens;
  for (unsigned i = 0; i < n; ++i) {
    auto name = in.bytes();
    auto line = in.number();
    if (name.empty() || !line || line > native::library_ir::maxSource)
      fail("invalid CDE token");
    tokens.push_back({string(name), int(line), {}});
    if (native::library_ir::closeOf(name))
      tokens.back().children = readConfigTree(in, depth + 1);
  }
  return tokens;
}

void Evaluator::load(const path &file) {
  try {
    if (auto *unit = native::library_ir::lookup(file)) {
      native::library_ir::Reader in{unit->config};
      files.push_back(readConfigTree(in));
      in.finish();
    } else {
      std::ifstream stream(file);
      if (!stream)
        fail("cannot open " + file.string());
      string text((std::istreambuf_iterator<char>(stream)),
                  std::istreambuf_iterator<char>());
      files.push_back(Lexer{text}.group());
    }
    Slice tokens(files.back());
    for (size_t i = 0; i < tokens.size(); ++i) {
      if (tokens[i].name != "class" || i + 2 >= tokens.size())
        continue;
      Reader r{tokens.subspan(i + 1)};
      auto name = r.next().name;
      Slice params = r.is("(") ? r.group("(") : Slice{};
      if (i && tokens[i - 1].name == "case" && !params.empty()) {
        // Only the products used by the compiled generators are in this
        // evaluator's import scope. Other Scala code in the files is inert.
        static const std::set<string> known = {"BoomTileParams",
                                               "BoomTileAttachParams",
                                               "BTBParams",
                                               "BHTParams",
                                               "ShuttleTileParams",
                                               "ShuttleTileAttachParams",
                                               "ShuttleCrossingParams",
                                               "ShuttleCoreParams",
                                               "ShuttleDCacheParams",
                                               "RocketTileAttachParams",
                                               "RocketTileParams",
                                               "RocketTileBoundaryBufferParams",
                                               "RocketCrossingParams",
                                               "DCacheParams",
                                               "ICacheParams",
                                               "IssueParams",
                                               "FtqParameters",
                                               "FPUParams",
                                               "RocketCoreParams",
                                               "BoomCoreParams",
                                               "MulDivParams"};
        if (known.contains(name))
          products.emplace(name, signature(params));
        if (name == "BoomCoreParams" || name == "RocketCoreParams" ||
            name == "ShuttleCoreParams" || name == "ShuttleTileParams") {
          size_t b = index(r.rest, "{");
          if (b >= r.rest.size())
            fail("missing core body");
          derived.emplace(name, r.rest[b].children);
        }
      }
      if (!r.eat("extends") || r.rest.empty() ||
          (file.filename() != "Configs.scala" &&
           file.filename() != "config-mixins.scala"))
        continue;
      // The imported shuttle.common.With*Shuttle* mixins share a file
      // with cache overrides whose simple names shadow Rocket imports.
      if (file == shuttle / "common/Configs.scala" &&
          name.find("Shuttle") == string::npos)
        continue;
      string parent = r.next().name;
      string typeArg;
      if (r.is("[")) {
        auto param = r.group("[");
        if (param.size() != 1)
          continue;
        typeArg = param[0].name;
      }
      if (!r.is("("))
        continue;
      Slice body = r.group("(");
      auto extra = r.is("{") ? r.group("{") : Slice{};
      if (!classes
               .emplace(name, Definition{params, body, extra, parent, typeArg})
               .second)
        fail("duplicate Config " + name);
    }
    if (file.filename() == "consts.scala") {
      for (auto &t : tokens)
        if (t.name == "{") {
          Slice body = t.children;
          for (size_t i = 0; i + 3 < body.size(); ++i) {
            if (body[i].name == "val" && (body[i + 1].name.starts_with("IQ_") ||
                body[i + 1].name.starts_with("IQT_")) &&
                body[i + 2].name == "=") {
              size_t end = i + 3;
              while (end < body.size() && body[end].line == body[i].line)
                ++end;
              auto value = expr(body.subspan(i + 3, end - i - 3), {});
              if ((value.type != "Int" && value.type != "UInt") ||
                  !constants.emplace(body[i + 1].name, std::move(value)).second)
                bad(body.subspan(i), "invalid IQ constant");
            }
          }
        }
    }
  } catch (const std::exception &e) {
    throw std::runtime_error(file.string() + ": " + e.what());
  }
}

// Rocket Chip supplies the base parameter classes for both tile families.
// Bring BOOM into scope on demand, including in mixed Config compositions.
void Evaluator::importBoom() {
  if (boom.empty() || !native::library_ir::hasDirectory(boom))
    return;
  for (auto path : boomFiles)
    load(boom / path);
  boom.clear();
}

void Evaluator::importShuttle() {
  if (shuttle.empty() || !native::library_ir::hasDirectory(shuttle))
    return;
  for (auto file : {"common/Configs.scala", "common/Parameters.scala",
                    "common/Tile.scala", "dmem/DCache.scala"})
    load(shuttle / file);
  load(predictorSource);
  shuttle.clear();
}

Evaluator::Evaluator(const path &sources, int beat, int blockSize, int bits)
    : boom(sources / "boom/src/main/scala/v4") {
  shuttle = sources / "shuttle/src/main/scala";
  auto rocket = sources / "rocket-chip/src/main/scala";
  predictorSource = rocket / "rocket/BTB.scala";
  for (auto path : rocketFiles)
    load(rocket / path);
  defaults.emplace("TilesLocated(InSubsystem)", V("Seq"));
  defaults.emplace("NumTiles", V::integer(0));
  defaults.emplace("CacheBlockBytes", V::integer(blockSize));
  defaults.emplace("NativeMemoryTransactions", V::integer(8));
  defaults.emplace("MaxHartIdBits", V::integer(bits));
  defaults.emplace("MonitorsEnabled", V::boolean(true));
  defaults.emplace("PossibleTileLocations", V("Seq"));
  defaults.at("PossibleTileLocations").items.emplace_back("InSubsystem");
  V bus("SystemBusParams");
  bus.fields.emplace("beatBytes", V::integer(beat));
  bus.fields.emplace("blockBytes", V::integer(blockSize));
  defaults.emplace("SystemBusKey", std::move(bus));
}

string keyName(Slice s, const Env &scope) {
  Reader r{s};
  auto key = r.next().name;
  if (key == "TilesLocated") {
    Reader loc{r.group("(")};
    auto id = loc.next().name;
    loc.done();
    if (id.starts_with('`'))
      id = id.substr(1, id.size() - 2);
    auto var = scope.find(id);
    if (var != scope.end())
      id = var->second.type;
    key += "(" + id + ")";
  }
  r.done();
  return key;
}

void Evaluator::extend(Slice s, const Env &scope) {
  if (s.empty())
    bad(s, "empty Config");
  if (chain.size() >= 256)
    bad(s, "too many Config fragments");
  if (s.back().name == "++")
    bad(s, "missing Config");
  if (s[0].name == "(" && s.size() > 1 && s[1].name == "=>") {
    Reader r{s};
    auto names = split(r.group("("));
    if (names.size() != 3)
      bad(s, "Config requires three parameter views");
    r.need("=>");
    Fragment f{scope, cases(r.group("{")), {}};
    r.done();
    for (int i = 0; i < 3; ++i) {
      if (names[i].size() != 1)
        bad(names[i], "invalid view");
      V view("View");
      view.fields.emplace("offset",
                          V::integer(i == 0 ? 0 : int(chain.size()) + i - 1));
      if (!f.values.emplace(names[i][0].name, std::move(view)).second)
        bad(names[i], "duplicate parameter");
    }
    chain.push_back(std::move(f));
    return;
  }
  for (Slice part : split(s, "++")) {
    Reader r{part};
    if (r.is("(")) {
      extend(r.group("("), scope);
      r.done();
      continue;
    }
    r.need("new");
    string name = r.next().name;
    auto args = r.is("(") ? r.group("(") : Slice{};
    r.done();
    install(name, args, scope);
  }
}

void Evaluator::install(const string &name, Slice args, const Env &scope) {
  if (name == "Config") {
    extend(args, scope);
    return;
  }
  if (name == "WithNAdapterCores") {
    // Native platform mixin. Use the same CDE evaluator as the upstream
    // constructors so site overrides and up(NumTiles) work across families.
    const bool legacy = split(args).size() == 2;
    Signature formals{{"name", "String", {}}, {"n", "Int", {}}};
    if (!legacy)
      formals.insert(formals.end(), {{"protocol", "String", {}},
                                     {"endSourceId", "Int", {}},
                                     {"probeSource", "Int", {}},
                                     {"idBits", "Int", {}}});
    auto env = bind(formals, args, scope);
    const auto &id = env.at("name").asString();
    auto letter = [](char c) {
      return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z');
    };
    if (id.empty() || !letter(id.front()) ||
        !std::all_of(id.begin(), id.end(), [&](char c) {
          return letter(c) || (c >= '0' && c <= '9') || c == '_';
        }))
      bad(args, "invalid adapter identifier");
    if (env.at("n").asInt() < 1 || env.at("n").asInt() > 64)
      bad(args, "adapter count must be in [1,64]");
    if (legacy) {
      env.emplace("protocol", V::string("ul"));
      env.emplace("endSourceId", V::integer(1));
      env.emplace("probeSource", V::integer(0));
      env.emplace("idBits", V::integer(0));
      env.emplace("wordBytes", V::integer(4));
    } else {
      const auto &protocol = env.at("protocol").asString();
      if (protocol != "tlc" && protocol != "axi4" && protocol != "axi4wt")
        bad(args, "unknown CPU adapter protocol");
      env.emplace("wordBytes", V::integer(protocol == "tlc" ? 0 : 8));
    }
    products.try_emplace("AdapterTileParams",
                         Signature{{"name", "String", {}},
                                   {"tileId", "Int", {}},
                                   {"beatBytes", "Int", {}},
                                   {"wordBytes", "Int", {}},
                                   {"endSourceId", "Int", {}},
                                   {"protocol", "String", {}},
                                   {"probeSource", "Int", {}},
                                   {"idBits", "Int", {}}});
    products.try_emplace("AdapterTileAttachParams",
                         Signature{{"tileParams", "AdapterTileParams", {}}});
    static const auto rules = Lexer{R"(
      (site, here, up) => {
        case TilesLocated(InSubsystem) => {
          val prev = up(TilesLocated(InSubsystem), site)
          val offset = up(NumTiles)
          List.tabulate(n)(i => AdapterTileAttachParams(AdapterTileParams(
            name, offset + i, site(SystemBusKey).beatBytes,
            wordBytes, endSourceId, protocol, probeSource, idBits))) ++ prev
        }
        case NumTiles => up(NumTiles) + n
      }
    )"}.group();
    extend(rules, env);
    return;
  }
  if (!classes.contains(name) && name.find("Shuttle") != string::npos)
    importShuttle();
  if (!classes.contains(name))
    importBoom();
  auto it = classes.find(name);
  if (it == classes.end())
    bad(args, "unsupported Config fragment " + name);
  if (!expanding.insert(name).second)
    bad(args, "recursive Config fragment " + name);
  auto &d = it->second;
  Env values;
  if (!d.body.empty()) {
    // Evaluate the delegation of Rocket's secondary constructor, including
    // the hierarchical location patterns and crossing parameters.
    Reader aux{d.body};
    aux.need("def");
    aux.need("this");
    auto secondary = signature(aux.group("("));
    aux.need("=");
    aux.need("this");
    auto delegate = aux.group("(");
    aux.done();
    if (split(args).size() <= secondary.size()) {
      auto env = bind(secondary, args, scope);
      values = bind(signature(d.parameters), delegate, env);
    } else
      values = bind(signature(d.parameters), args, scope);
  } else
    values = bind(signature(d.parameters), args, scope);
  if (d.parent == "TileAttachConfig") {
    // Native CDE intrinsic for TileAttachConfig[T](f). The unqualified
    // constructor maps f only over instances of T at every tile ID.
    if (d.typeArg.empty())
      fail("missing tile type argument");
    auto f = expr(d.expression, values);
    if (f.type != "Function")
      bad(d.expression, "expected a function");
    chain.push_back({{{"f", std::move(f)}}, {}, d.typeArg});
  } else
    install(d.parent, d.expression, values);
  expanding.erase(name);
}

V Evaluator::lookup(size_t from, const string &key) {
  Query query{from, key};
  if (auto i = memo.find(query); i != memo.end())
    return i->second;
  if (!active.insert(query).second)
    fail("cyclic CDE lookup of " + key);
  for (size_t i = from; i < chain.size(); ++i) {
    auto &f = chain[i];
    if (!f.alterType.empty() && key == "TilesLocated(InSubsystem)") {
      auto tiles = lookup(i + 1, key);
      for (auto &tile : tiles.items)
        if (tile.type == f.alterType)
          tile = apply(f.values.at("f"), tile);
      active.erase(query);
      memo.emplace(query, tiles);
      return tiles;
    }
    for (auto &[pattern, body] : f.rules) {
      if (pattern[0].name != "_" &&
          pattern[0].name != key.substr(0, key.find('(')))
        continue;
      auto rule = keyName(pattern, f.values);
      if (rule != key && rule != "_")
        continue;
      auto result = expr(body, f.values);
      active.erase(query);
      memo.emplace(query, result);
      return result;
    }
  }
  active.erase(query);
  auto d = defaults.find(key);
  if (d == defaults.end())
    fail("unbound parameter " + key);
  return d->second;
}

Env Evaluator::arguments(Slice args, const Env &scope, const Signature *sig) {
  Env values;
  size_t i = 0;
  bool named = false;
  for (auto arg : split(args)) {
    string key;
    if (arg.size() >= 2 && arg[1].name == "=") {
      named = true;
      key = arg[0].name;
      if (sig && std::none_of(sig->begin(), sig->end(),
                              [&](auto &f) { return f.key == key; }))
        bad(arg, "unknown named argument " + key);
      arg = arg.subspan(2);
    } else {
      if (named || !sig || i >= sig->size())
        bad(arg, "unexpected positional argument");
      key = (*sig)[i++].key;
    }
    V value;
    if (sig &&
        std::any_of(
            sig->begin(), sig->end(),
            [&](auto &f) { return f.key == key && f.type == "Function"; }) &&
        (index(arg, "=>") < arg.size() ||
         (!arg.empty() && arg.front().name == "_"))) {
      value = V("Function");
      value.fields.emplace("id", V::integer(int(closures.size())));
      closures.push_back({arg, scope});
    } else
      value = expr(arg, scope);
    if (!values.emplace(key, std::move(value)).second)
      bad(arg, "duplicate argument " + key);
  }
  return values;
}

void Evaluator::fill(Env &values, const Signature &formals) {
  for (auto &[key, type, init] : formals) {
    if (!values.contains(key)) {
      if (init.empty())
        fail("missing required argument " + key);
      values.emplace(key, expr(init, {}));
    }
  }
  checkFields(values, formals);
}

void Evaluator::checkFields(const Env &values, const Signature &formals) {
  for (auto &field : formals) {
    auto &key = field.key;
    auto &type = field.type;
    const auto &v = values.at(key);
    if ((type == "Int" || type == "Boolean" || type == "String" ||
         type == "Function" || type == "Seq" || products.contains(type)) &&
        v.type != type)
      fail("expected " + type + " for " + key);
    if (type == "Function2" && v.type != "Predictor")
      fail("expected predictor callback for " + key);
  }
}

Env Evaluator::bind(const Signature &formals, Slice args, const Env &scope) {
  Env vals = arguments(args, scope, &formals);
  fill(vals, formals);
  return vals;
}

V Evaluator::construct(const string &name, Slice args, const Env &scope) {
  V v(name);
  if (name.starts_with("Boom") || name == "IssueParams" || name == "FtqParameters")
    importBoom();
  auto sig = products.find(name);
  if (sig != products.end())
    v.fields = bind(sig->second, args, scope);
  else {
    // Leaf records outside the supported constructor schemas retain their
    // explicit fields. No constructor body is emulated for those leaves.
    static const std::set<string> leaf = {"SynchronousCrossing",
                                          "AsynchronousCrossing",
                                          "RationalCrossing",
                                          "HierarchicalElementMasterPortParams",
                                          "HierarchicalElementSlavePortParams",
                                          "NoResetCrossing",
                                          "BTBParams",
                                          "BHTParams",
                                          "ClockSinkParameters",
                                          "SystemBusParams",
                                          "BoomTageParams",
                                          "BoomSlowBTBParams",
                                          "BoomBTBParams",
                                          "BoomBIMParams",
                                          "BoomGMicroBTBParams",
                                          "BoomHBIMParams"};
    if (!leaf.contains(name))
      bad(args, "unsupported constructor " + name);
    v.fields = arguments(args, scope);
  }
  derive(v);
  return v;
}

void Evaluator::derive(V &v) {
  if (auto d = derived.find(v.type); d != derived.end()) {
    auto s = d->second;
    // Read core geometry from Scala vals, before the first CSR declaration.
    for (size_t i = 0; i + 3 < s.size(); ++i) {
      if (s[i].name != "val")
        continue;
      auto key = s[i + 1].name;
      if (key != "xLen" && key != "fetchWidth" && key != "decodeWidth" &&
          key != "retireWidth" && key != "instBits" &&
          !(v.type == "ShuttleCoreParams" &&
            (key == "pgLevels" || key == "useVM" || key == "useHypervisor" ||
             key == "useAtomics" || key == "useAtomicsOnlyForIO" ||
             key == "haveCFlush" || key == "nPTECacheEntries" || key == "fpu" ||
             key == "nPMPs" || key == "nBreakpoints" || key == "mulDiv" ||
             key == "useCompressed" || key == "useZbb" || key == "useZbs" ||
             key == "haveBasicCounters" || key == "mcontextWidth" ||
             key == "scontextWidth" || key == "misaWritable" ||
             key == "mtvecInit" || key == "mtvecWritable" ||
             key == "nLocalInterrupts" || key == "nPerfCounters" ||
             key == "useRVE" || key == "useUser" || key == "useDebug" ||
             key == "useNMI" || key == "haveFSDirty" ||
             key == "useConditionalZero")) &&
          !(v.type == "ShuttleTileParams" && key == "dcache"))
        continue;
      auto rest = s.subspan(i + 2);
      auto n = index(rest, "=");
      if (n >= rest.size())
        bad(rest, "missing initializer");
      rest = rest.subspan(n + 1);
      size_t end = 0;
      while (end < rest.size() && rest[end].line == s[i].line)
        ++end;
      v.fields.insert_or_assign(key, expr(rest.first(end), v.fields));
    }
  }
}

vector<Slice> statements(Slice s) {
  vector<Slice> lines;
  while (!s.empty()) {
    size_t n = 1;
    while (n < s.size() && s[n].line == s[0].line && s[n].name != ";")
      ++n;
    lines.push_back(s.first(n));
    s = s.subspan(n);
    if (!s.empty() && s[0].name == ";")
      s = s.subspan(1);
  }
  return lines;
}

V Evaluator::block(Slice s, Env scope) {
  while (!s.empty() && s.front().name == "val") {
    Reader r{s};
    r.need("val");
    auto name = r.next().name;
    r.need("=");
    auto line = r.rest;
    size_t n = 0;
    while (n < line.size() && line[n].line == line[0].line &&
           line[n].name != ";")
      ++n;
    auto val = expr(line.first(n), scope);
    if (!scope.emplace(name, std::move(val)).second)
      bad(s, "duplicate val " + name);
    s = line.subspan(n);
    if (!s.empty() && s[0].name == ";")
      s = s.subspan(1);
  }
  return expr(s, scope);
}

V Evaluator::apply(const V &fn, const V &arg) {
  const auto &closure = closures.at(fn.at("id").asInt());
  auto result = map(closure.function, {arg}, closure.captured);
  return std::move(result.items.at(0));
}

V Evaluator::map(Slice fn, const ValueList &items, const Env &scope) {
  V result("Seq");
  if (fn.empty())
    bad(fn, "missing map body");
  if (fn[0].name == "case") {
    auto rules = cases(fn);
    for (auto &item : items) {
      bool found = false;
      for (auto &[pattern, body] : rules) {
        Reader p{pattern};
        auto binding = p.next().name;
        bool match = true;
        if (p.eat(":"))
          match = item.type == p.next().name;
        p.done();
        if (!match)
          continue;
        auto env = scope;
        env[binding] = item;
        result.items.push_back(block(body, std::move(env)));
        found = true;
        break;
      }
      if (!found)
        bad(fn, "non-exhaustive match");
    }
  } else {
    Reader r{fn};
    string binding = "_";
    if (fn.size() > 1 && fn[1].name == "=>") {
      binding = r.next().name;
      r.need("=>");
    }
    for (auto &item : items) {
      auto env = scope;
      env[binding] = item;
      result.items.push_back(block(r.rest, std::move(env)));
    }
  }
  return result;
}

V range(int lo, int hi) {
  if (int64_t(hi) - lo > 4096)
    fail("generator range is too large");
  V seq("Seq");
  for (int i = lo; i < hi; ++i)
    seq.items.push_back(V::integer(i));
  return seq;
}

int checked(int64_t n) {
  if (n > std::numeric_limits<int>::max() ||
      n < std::numeric_limits<int>::min())
    fail("Int overflow");
  return int(n);
}

V Evaluator::expr(Slice s, const Env &scope) {
  if (!fuel-- || ++depth > 256)
    fail("evaluation limit exceeded");
  struct Enter {
    size_t &depth;
    ~Enter() { --depth; }
  } enter{depth};
  if (s.empty())
    bad(s, "empty expression");
  if (s[0].name == "if") {
    Reader r{s};
    r.need("if");
    bool c = expr(r.group("("), scope).asBool();
    size_t n = index(r.rest, "else");
    if (n == r.rest.size())
      bad(s, "missing else");
    return expr(c ? r.rest.first(n) : r.rest.subspan(n + 1), scope);
  }
  if (s[0].name == "(" && s.size() > 1 && s[1].name == "=>")
    return predictor(s, scope);
  // Delimited subexpressions are already grouped. Split the rightmost
  // operator of lowest precedence to preserve Scala's left associativity.
  int best = 100;
  size_t pos = 0;
  for (size_t i = 1; i < s.size(); ++i) {
    auto &op = s[i].name;
    int priority = op == ">" || op == "<" || op == "=="   ? 0
                   : op == "until"                        ? 1
                   : op == ":+"                           ? 2
                   : op == "++" || op == "+" || op == "-" ? 3
                   : op == "*" || op == "/" || op == "%"  ? 4
                                                          : 100;
    if (priority < 100 && priority <= best) {
      best = priority;
      pos = i;
    }
  }
  if (pos) {
    auto a = expr(s.first(pos), scope);
    auto b = expr(s.subspan(pos + 1), scope);
    auto &op = s[pos].name;
    if (op == "until")
      return range(a.asInt(), b.asInt());
    if (op == "++" || op == ":+") {
      if (a.type != "Seq" || (op == "++" && b.type != "Seq"))
        bad(s, "expected sequences");
      if (op == ":+")
        a.items.push_back(std::move(b));
      else
        for (auto &v : b.items)
          a.items.push_back(std::move(v));
      return a;
    }
    int64_t x = a.asInt(), y = b.asInt();
    if (op == ">")
      return V::boolean(x > y);
    if (op == "<")
      return V::boolean(x < y);
    if (op == "==")
      return V::boolean(x == y);
    if (op == "+")
      return V::integer(checked(x + y));
    if (op == "-")
      return V::integer(checked(x - y));
    if (op == "*")
      return V::integer(checked(x * y));
    if (y == 0)
      bad(s, "division by zero");
    return V::integer(checked(op == "/" ? x / y : x % y));
  }
  Reader r{s};
  auto &head = r.next();
  string name = head.name;
  V value;
  if (name == "(") {
    if (index(head.children, ",") == head.children.size())
      value = expr(head.children, scope);
    else {
      value = V("Seq");
      for (auto part : split(head.children))
        value.items.push_back(expr(part, scope));
    }
  } else if (name == "{")
    value = block(head.children, scope);
  else if (name == "true" || name == "false")
    value = V::boolean(name == "true");
  else if (name == "Nil")
    value = V("Seq");
  else if (name.starts_with('"')) {
    if (name.find('\\') != string::npos)
      bad(s, "escaped strings are unsupported");
    value = V::string(name.substr(1, name.size() - 2));
  } else if (std::isdigit(static_cast<unsigned char>(name[0])))
    value = V::integer(integer(name));
  else if (name == "-" && r.rest.size() == 1)
    value = V::integer(-integer(r.next().name));
  else if (auto it = scope.find(name); it != scope.end()) {
    auto &v = it->second;
    if (v.type == "View" && r.is("(")) {
      auto args = split(r.group("("));
      if (args.empty() || args.size() > 2)
        bad(s, "invalid view arguments");
      if (args.size() == 2 && expr(args[1], scope).type != "View")
        bad(s, "expected site View");
      value = lookup(v.at("offset").asInt(), keyName(args[0], scope));
    } else if (v.type == "Function" && r.is("("))
      value = apply(v, expr(r.group("("), scope));
    else
      value = v;
  } else if (auto it = constants.find(name); it != constants.end())
    value = it->second;
  else if (name == "None" || name == "InSubsystem" || name == "CBUS" ||
           name == "SBUS")
    value = V(name);
  else if (name == "Some" || name == "BigInt")
    value = expr(r.group("("), scope);
  else if (name == "log2Up") {
    int n = expr(r.group("("), scope).asInt();
    if (n <= 0)
      bad(s, "expected positive argument");
    value = V::integer(std::max(1, int(std::bit_width(unsigned(n - 1)))));
  } else if (name == "List" && r.eat(".")) {
    r.need("tabulate");
    int n = expr(r.group("("), scope).asInt();
    value = map(r.group("("), range(0, n).items, scope);
  } else if (name == "Seq" || name == "List") {
    value = V("Seq");
    for (auto arg : split(r.group("(")))
      value.items.push_back(expr(arg, scope));
  } else if (name == "HierarchicalElementMasterPortParams" ||
             name == "HierarchicalElementSlavePortParams") {
    if (r.eat(".")) {
      r.need("locationDefault");
      auto where = expr(r.group("("), scope);
      if (where.type != "InSubsystem")
        bad(s, "only InSubsystem is supported");
      value = V(name);
      value.fields.emplace("location", std::move(where));
    } else
      value = construct(name, r.group("("), scope);
  } else {
    if (name == "freechips") {
      r.need(".");
      r.need("rocketchip");
      r.need(".");
      r.need("tile");
      r.need(".");
      name = r.next().name;
    }
    value = construct(name, r.group("("), scope);
  }
  while (!r.rest.empty()) {
    if (r.eat("match")) {
      bool found = false;
      for (auto &[pattern, body] : cases(r.group("{"))) {
        if (pattern[0].name == value.type) {
          if (pattern.size() != 1)
            bad(pattern, "unsupported match");
          value = expr(body, scope);
          found = true;
          break;
        }
      }
      if (!found)
        bad(s, "non-exhaustive match");
      continue;
    }
    if (!r.is("map"))
      r.need(".");
    auto method = r.next().name;
    if (method == "copy") {
      auto updates = arguments(r.group("("), scope);
      for (auto &[key, v] : updates) {
        if (!value.fields.contains(key))
          bad(s, "unknown copy field " + key);
        value.fields.at(key) = std::move(v);
      }
      if (auto sig = products.find(value.type); sig != products.end())
        checkFields(value.fields, sig->second);
      derive(value);
    } else if (method == "map" && value.type != "Seq") {
      // Normalized Scala Option. Execute the lambda iff this value is Some.
      auto fn = r.is("(") ? r.group("(") : r.group("{");
      if (value.type != "None") {
        if (!products.contains(value.type))
          bad(s, "expected Option or Seq");
        value = map(fn, {value}, scope).items.at(0);
      }
    } else if (method == "map" || method == "flatMap") {
      if (value.type != "Seq")
        bad(s, "expected sequence");
      auto values =
          map(r.is("(") ? r.group("(") : r.group("{"), value.items, scope);
      if (method == "flatMap") {
        value.items.clear();
        for (auto &list : values.items) {
          if (list.type != "Seq")
            bad(s, "expected sequence in flatMap");
          for (auto &item : list.items)
            value.items.push_back(std::move(item));
        }
      } else
        value = std::move(values);
    } else if (method == "max") {
      if (value.type != "Seq" || value.items.empty())
        bad(s, "max requires a nonempty sequence");
      int n = value.items[0].asInt();
      for (auto &item : value.items)
        n = std::max(n, item.asInt());
      value = V::integer(n);
    } else if (method == "U" && value.type == "Int") {
      // BOOM v3 uses UInt literals for its issue queue tags. Keep their
      // hardware type until .litValue converts them back to BigInt.
      Reader width{r.group("(")};
      auto n = expr(width.rest.first(index(width.rest, ".")), scope).asInt();
      width.next();
      width.need(".");
      width.need("W");
      width.done();
      auto number = value.asInt();
      if (n < 1 || number < 0 || int(std::bit_width(unsigned(number))) > n)
        bad(s, "invalid UInt literal width");
      value = V("UInt");
      value.fields.emplace("litValue", V::integer(number));
    } else if (method == "beatBits" && value.type == "SystemBusParams")
      value = V::integer(checked(int64_t(value.at("beatBytes").asInt()) * 8));
    else {
      auto v = value.at(method);
      value = std::move(v);
    }
  }
  return value;
}

// Execute the BOOM BranchPredictionBankResponse => (Seq[Bank],Response)
// callback symbolically. Preserve both creation and return order, which
// differ for the upstream TAGE-L configuration.
V Evaluator::predictor(Slice s, const Env &scope) {
  Reader r{s};
  auto params = split(r.group("("));
  if (params.size() != 2)
    bad(s, "expected branch predictor lambda");
  auto parameter = [](Slice decl, string_view type) {
    Reader p{decl};
    auto name = p.next().name;
    p.need(":");
    p.need(type);
    p.done();
    return name;
  };
  auto input = parameter(params[0], "BranchPredictionBankResponse");
  auto p = parameter(params[1], "Parameters");
  r.need("=>");
  V result("Predictor"), banks("Seq"), order("Seq"), connections("Seq");
  std::set<string> names;
  Env e = scope;
  string output;
  bool invalid = false;
  std::set<string> invalidated;
  std::set<std::pair<string, int>> drivers;
  if (r.is("(")) {
    auto pair = split(r.group("("));
    if (pair.size() != 2 || pair[0].size() != 1 || pair[0][0].name != "Nil" ||
        pair[1].size() != 1 || pair[1][0].name != input)
      bad(s, "unexpected predictor body");
    output = "resp_in";
  } else {
    auto lines = statements(r.group("{"));
    for (auto line : lines) {
      if (!output.empty())
        bad(line, "unexpected statement after predictor result");
      Reader stmt{line};
      if (stmt.eat("val")) {
        string instance = stmt.next().name;
        stmt.need("=");
        if (stmt.eat("Module")) {
          Reader module{stmt.group("(")};
          module.need("new");
          V bank(module.next().name);
          if (!bank.type.ends_with("BranchPredictorBank"))
            bad(line, "expected predictor bank");
          V args("Seq");
          for (auto arg : split(module.group("(")))
            args.items.push_back(expr(arg, e));
          Reader arg{module.group("(")};
          arg.need(p);
          arg.done();
          module.done();
          if (instance == input || instance == p || e.contains(instance) ||
              !names.insert(instance).second)
            bad(line, "duplicate predictor");
          bank.fields.emplace("instance", V::string(instance));
          bank.fields.emplace("args", std::move(args));
          banks.items.push_back(std::move(bank));
          e.emplace(instance, V::string(instance));
        } else {
          auto v = expr(stmt.rest, e);
          if (!e.emplace(instance, std::move(v)).second)
            bad(line, "duplicate val");
          continue;
        }
      } else if (stmt.is("(")) {
        auto pair = split(stmt.group("("));
        if (pair.size() != 2)
          bad(line, "expected predictor result pair");
        order = expr(pair[0], e);
        Reader out{pair[1]};
        output = out.next().name;
        if (!names.contains(output))
          bad(line, "unknown output");
        out.need(".");
        out.need("io");
        out.need(".");
        out.need("resp");
        out.done();
      } else {
        auto variable = stmt.next().name;
        stmt.need(".");
        if (stmt.eat("map")) {
          auto v = e.find(variable);
          if (v == e.end() || v->second.type != "Seq" ||
              v->second.items.size() != names.size())
            bad(line, "unexpected predictor map");
          Reader fn{stmt.group("(")};
          fn.need("_");
          fn.need(".");
          fn.need("io");
          fn.need(":=");
          fn.need("DontCare");
          fn.done();
          if (invalid || !connections.items.empty())
            bad(line, "late or duplicate invalidation");
          for (auto &item : v->second.items)
            invalidated.insert(item.asString());
          if (invalidated != names)
            bad(line, "invalid predictor map");
          invalid = true;
        } else {
          if (!names.contains(variable))
            bad(line, "unknown predictor");
          stmt.need("io");
          stmt.need(".");
          stmt.need("resp_in");
          auto port = expr(stmt.group("("), e);
          if (port.asInt() < 0 ||
              !drivers.emplace(variable, port.asInt()).second)
            bad(line, "invalid or duplicated predictor input");
          stmt.need(":=");
          auto src = stmt.next().name;
          if (src == input)
            src = "resp_in";
          else {
            if (!names.contains(src))
              bad(line, "unknown predictor");
            stmt.need(".");
            stmt.need("io");
            stmt.need(".");
            stmt.need("resp");
          }
          V conn("Connect");
          conn.fields.emplace("dst", V::string(variable));
          conn.fields.emplace("port", std::move(port));
          conn.fields.emplace("src", V::string(src));
          connections.items.push_back(std::move(conn));
        }
      }
      stmt.done();
    }
  }
  r.done();
  auto remaining = names;
  for (auto &item : order.items)
    if (!remaining.erase(item.asString()))
      bad(s, "unexpected predictor bank");
  if (output.empty() || !remaining.empty() || order.type != "Seq" ||
      (invalid && invalidated != names))
    bad(s, "invalid predictor return");
  result.fields.emplace("banks", std::move(banks));
  result.fields.emplace("order", std::move(order));
  result.fields.emplace("connections", std::move(connections));
  result.fields.emplace("output", V::string(output));
  result.fields.emplace("invalidate", V::boolean(invalid));
  return result;
}

} // namespace

Config evaluate(const path &sources, string_view expression, int beat,
                int block, int bits, bool boomV3) {
  Evaluator evaluator(sources, beat, block, bits);
  if (boomV3)
    evaluator.boom = sources / "boom/src/main/scala/v3";
  auto tokens = Lexer{expression}.group();
  evaluator.extend(tokens, {});
  auto lookup = [&](const string &key) { return evaluator.lookup(0, key); };
  auto tiles = lookup("TilesLocated(InSubsystem)");
  int n = lookup("NumTiles").asInt();
  if (tiles.type != "Seq" || n < 0 || tiles.items.size() != size_t(n))
    fail("NumTiles disagrees with TilesLocated");
  for (auto &tile : tiles.items) {
    if (tile.type == "AdapterTileAttachParams") {
      auto &p = tile.fields.at("tileParams");
      const auto beat = p.at("beatBytes").asInt();
      const auto word = p.at("wordBytes").asInt();
      const auto sources = p.at("endSourceId").asInt();
      const auto probe = p.at("probeSource").asInt();
      const auto bits = p.at("idBits").asInt();
      const auto &protocol = p.at("protocol").asString();
      if (protocol == "tlc") {
        if (!native::diplomacy::validTLC(sources, probe) || bits || word ||
            beat != 16 || lookup("CacheBlockBytes").asInt() != 64)
          fail("invalid TL-C adapter transfer geometry");
      } else if (protocol == "axi4" || protocol == "axi4wt") {
        if (!native::diplomacy::validAXI4(sources, bits) || probe ||
            word != 8 || beat != 16)
          fail("invalid AXI4 adapter transfer geometry");
      } else {
        if (protocol != "ul" || word != 4 || sources != 1 || probe || bits ||
            beat < 4 || !std::has_single_bit(unsigned(beat)))
          fail("invalid adapter transfer geometry");
        // Keep the original two-argument mixin's serialized product stable.
        p.fields.erase("protocol");
        p.fields.erase("probeSource");
        p.fields.erase("idBits");
      }
      continue;
    }
    if (tile.type != "BoomTileAttachParams" &&
        tile.type != "ShuttleTileAttachParams" &&
        tile.type != "RocketTileAttachParams")
      fail("unsupported attachment " + tile.type);
    auto &params = tile.at("tileParams");
    auto &cache = params.at("dcache");
    if (cache.type == "DCacheParams") {
      auto n = cache.at("nSets").asInt();
      if (cache.at("scratch").type == "None") {
        if (n < 1 || !std::has_single_bit(unsigned(n)))
          fail("DCache nSets must be a power of two");
      } else if (cache.at("nWays").asInt() != 1 ||
                 cache.at("nMSHRs").asInt() != 0)
        fail("scratchpad requires a direct-mapped blocking cache");
    }
  }
  int transactions = lookup("NativeMemoryTransactions").asInt();
  if (transactions != 4 && transactions != 8 && transactions != 16)
    fail("NativeMemoryTransactions must be 4, 8 or 16");
  return {std::move(tiles.items),
          n,
          lookup("SystemBusKey").at("beatBytes").asInt(),
          lookup("CacheBlockBytes").asInt(),
          lookup("MaxHartIdBits").asInt(),
          lookup("MonitorsEnabled").asBool(), transactions};
}
} // namespace meta

namespace native::library_ir {
string compileConfig(string_view key, string_view text) {
  auto in = [&](string_view prefix, auto &files) {
    return key.starts_with(prefix) &&
           std::find(std::begin(files), std::end(files),
                     key.substr(prefix.size())) != std::end(files);
  };
  if (!in("rocket-chip/src/main/scala/", ::meta::rocketFiles) &&
      !in("boom/src/main/scala/v4/", ::meta::boomFiles))
    return {};
  string out;
  ::meta::writeConfigTree(out, ::meta::Lexer{text}.group());
  return out;
}
} // namespace native::library_ir
