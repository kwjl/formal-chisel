// Loader for the native Large BOOM source tree. Bundle declarations are in
// dependency order. Class bodies remain source statements for the elaborator.
#pragma once

#include "library_ir.h"
#include "pla.h"

#include <charconv>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace native {

struct Type {
  std::string encoded;
  // Width for Scala .asUInt.getWidth metaprogramming. -1 means inferred.
  int64_t width = 0;
  std::vector<std::pair<std::string, bool>> leaves;
};

struct Class {
  std::string name, base, ports;
  std::vector<std::string> body;
  std::string scala;
  std::map<std::string, int> params;
};

struct Program {
  std::string top, annotations;
  std::map<std::string, Class> classes;
  std::map<std::string, Type> bundles;
  // Target names are resolved when the linked hierarchy receives instance
  // suffixes. A constructor can be used by several parents in the same run.
  struct Directives {
    bool inlineModule = false;
    std::vector<std::string> preserve;
    std::string resource;
  };
  std::map<std::string, Directives> directives;
  Program() = default;
  explicit Program(const std::filesystem::path &dir,
                   const std::set<std::string> &external = {});
};

namespace program_detail {
using std::string;
using View = std::string_view;

[[noreturn]] inline void bad(View what, View token) {
  throw std::runtime_error(string(what) + ": " + string(token.substr(0, 160)));
}

inline string read(const std::filesystem::path &file) {
  if (auto *unit = library_ir::lookup(file))
    return string(unit->text);
  std::ifstream stream(file, std::ios::binary | std::ios::ate);
  auto size = stream.tellg();
  if (size < 0 || size > 64 * 1024 * 1024)
    bad("missing or oversized file", file.string());
  string text(static_cast<size_t>(size), '\0');
  if (!stream.seekg(0).read(text.data(), size))
    bad("cannot read", file.string());
  return text;
}

inline View trim(View s) {
  constexpr View space = " \n\r\t";
  size_t start = s.find_first_not_of(space);
  if (start == View::npos)
    return {};
  return s.substr(start, s.find_last_not_of(space) - start + 1);
}

inline std::pair<View, View> split(View s, View delimiter) {
  auto i = s.find(delimiter);
  if (i == View::npos)
    bad("missing " + string(delimiter), s);
  return {trim(s.substr(0, i)), trim(s.substr(i + delimiter.size()))};
}

inline View inside(View s, View prefix, char end) {
  if (!s.starts_with(prefix) || !s.ends_with(end) || s.size() <= prefix.size())
    bad("expected " + string(prefix) + "..." + end, s);
  return trim(s.substr(prefix.size(), s.size() - prefix.size() - 1));
}

inline string name(View s) {
  constexpr View chars =
      "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_";
  if (s.empty() || s.find_first_not_of(chars) != View::npos)
    bad("invalid name", s);
  return string(s);
}

inline int integer(View s) {
  int n = 0;
  if (s.empty())
    bad("empty integer", s);
  auto [end, status] = std::from_chars(s.data(), s.data() + s.size(), n);
  if (status != std::errc{} || end != s.data() + s.size())
    bad("invalid integer", s);
  return n;
}

inline string word(uint32_t x) {
  return {char(x >> 24), char(x >> 16), char(x >> 8), char(x)};
}

inline string field(const string &key, bool bit) {
  return word(key.size()) + key + char(bit);
}

using Lines = std::vector<View>;
inline Lines lines(View source) {
  Lines result;
  while (!source.empty()) {
    auto end = source.find('\n');
    auto line = trim(source.substr(0, end));
    if (!line.empty() && !line.starts_with("//"))
      result.push_back(line);
    if (end == View::npos)
      break;
    source.remove_prefix(end + 1);
  }
  return result;
}

// Only whitespace outside JSON strings may be stripped. The CIRCT importer
// parses and validates the full annotation payload.
inline string compact(View json) {
  string out;
  bool quoted = false, escaped = false;
  for (char c : json) {
    if (!quoted && (c == ' ' || c == '\t' || c == '\n' || c == '\r'))
      continue;
    out += c;
    if (escaped)
      escaped = false;
    else if (quoted && c == '\\')
      escaped = true;
    else if (c == '"')
      quoted = !quoted;
  }
  if (quoted || !out.starts_with('[') || !out.ends_with(']'))
    bad("malformed annotations", json);
  return out;
}

constexpr size_t maxLeaves = 1 << 20;
inline Type type(View s, const std::map<string, Type> &bundles, unsigned depth);

// Both the Scala evaluator and the original source reader use this encoder.
// Aggregate declarations can be evaluated directly, without emitting a file.
struct RecordBuilder {
  string encoded;
  std::set<string> names;
  std::vector<Type> members;
  void append(View key, bool flip, Type value) {
    if (!names.insert(name(key)).second)
      bad("duplicate field", key);
    encoded += field(string(key), flip) + value.encoded;
    for (auto &[path, dir] : value.leaves) {
      path = "." + string(key) + path;
      dir ^= flip;
    }
    members.push_back(std::move(value));
  }
  void append(View declaration, const std::map<string, Type> &bundles) {
    auto [key, spec] = split(declaration, ":");
    bool flip = key.starts_with("flip ");
    if (flip)
      key = trim(key.substr(5));
    append(key, flip, type(spec, bundles, 0));
  }
  Type finish(View id) && {
    Type bundle{"\x06" + word(names.size()) + encoded, 0, {}};
    // Bulk connects visit fields in reverse declaration order, leaving
    // the order of each nested field (in particular Vec indices) intact.
    for (auto it = members.rbegin(); it != members.rend(); ++it) {
      if (bundle.leaves.size() + it->leaves.size() > maxLeaves)
        bad("too many bundle elements", id);
      bundle.width =
          it->width < 0 || bundle.width < 0 ? -1 : bundle.width + it->width;
      if (bundle.width > INT32_MAX)
        bad("excessive bundle width", id);
      for (auto &leaf : it->leaves)
        bundle.leaves.push_back(std::move(leaf));
    }
    return bundle;
  }
  void publish(const string &id, std::map<string, Type> &bundles) && {
    if (!bundles.emplace(name(id), std::move(*this).finish(id)).second)
      bad("duplicate bundle", id);
  }
};

inline Type type(View s, const std::map<string, Type> &bundles,
                 unsigned depth) {
  s = trim(s);
  if (depth > 64 || s.empty())
    bad("invalid or deeply nested type", s);
  if (s.starts_with("Vec(")) {
    auto [length, inner] = split(inside(s, "Vec(", ')'), ",");
    int n = integer(length);
    auto item = type(inner, bundles, depth + 1);
    if (n < 0 || n > 65536 || (n && item.leaves.size() > maxLeaves / n))
      bad("invalid vector length", length);
    Type result{"\x07" + word(n) + item.encoded, 0, {}};
    if (item.width > INT32_MAX || item.width * n > INT32_MAX)
      bad("excessive Vec width", length);
    result.width = item.width < 0 ? -1 : item.width * n;
    result.leaves.reserve(n * item.leaves.size());
    for (int i = 0; i < n; ++i)
      for (auto &[path, flip] : item.leaves)
        result.leaves.emplace_back("[" + std::to_string(i) + "]" + path, flip);
    return result;
  }
  if (auto it = bundles.find(string(s)); it != bundles.end())
    return it->second;
  // Standard Chisel channels are polymorphic in their payload.
  if (s.starts_with("Valid_") || s.starts_with("DecoupledIO_")) {
    RecordBuilder channel;
    if (s.starts_with("DecoupledIO_"))
      channel.append("ready", true, type("U1", bundles, depth + 1));
    channel.append("valid", false, type("U1", bundles, depth + 1));
    channel.append("bits", false,
                   type(s.substr(s.find('_') + 1), bundles, depth + 1));
    return std::move(channel).finish(s);
  }
  Type scalar{{}, 1, {{"", false}}};
  if (s == "Clock")
    scalar.encoded = "\x03";
  else if (s == "Reset")
    scalar.encoded = "\x04";
  else if (s == "AsyncReset")
    scalar.encoded = "\x05";
  else if (s.front() == 'U' || s.front() == 'S') {
    int width = s.size() == 1 ? -1 : integer(s.substr(1));
    if (s.size() > 1 && width < 0)
      bad("negative width", s);
    scalar.width = width;
    scalar.encoded = (s.front() == 'U' ? "\x01" : "\x02") + word(width);
  } else
    bad("unknown type", s);
  return scalar;
}

inline void loadBundles(const Lines &src, std::map<string, Type> &bundles) {
  for (size_t i = 0; i < src.size(); ++i) {
    auto id = name(inside(src[i], "bundle ", '{'));
    RecordBuilder builder;
    while (++i < src.size() && src[i] != "}")
      builder.append(src[i], bundles);
    if (i == src.size())
      bad("unclosed bundle", id);
    std::move(builder).publish(id, bundles);
  }
}

// An interpolation has the affine form ${i*scale+offset}. Descending
// traversals use a negative scale. Expressions are evaluated in 64 bits.
inline string expand(View line, const std::map<string, int> &vars) {
  string result;
  while (true) {
    size_t pos = line.find("${");
    if (pos == View::npos)
      return result.append(line);
    result.append(line.substr(0, pos));
    line.remove_prefix(pos + 2);
    auto end = line.find('}');
    if (end == View::npos)
      bad("unclosed interpolation", line);
    View expr = line.substr(0, end);
    auto id = name(expr.substr(0, expr.find_first_of("*+")));
    auto it = vars.find(id);
    if (it == vars.end())
      bad("unknown loop variable", id);
    expr.remove_prefix(id.size());
    int64_t value = it->second;
    if (expr.starts_with('*')) {
      expr.remove_prefix(1);
      auto scale = expr.substr(0, expr.find('+'));
      value *= integer(scale);
      expr.remove_prefix(scale.size());
    }
    if (expr.starts_with('+'))
      value += integer(expr.substr(1));
    else if (!expr.empty())
      bad("bad loop expression", expr);
    result += std::to_string(value);
    line.remove_prefix(end + 1);
  }
}

inline void unroll(const Lines &src, size_t begin, Class &cls) {
  struct Frame {
    string var; // empty for a when/else block
    size_t start;
    int limit;
    bool hasElse = false;
  };
  std::vector<Frame> stack;
  std::map<string, int> vars;
  size_t steps = 0;
  for (size_t i = begin; i + 1 < src.size(); ++i) {
    View s = src[i];
    if (++steps > 1000000 || stack.size() > 256)
      bad("expansion limit", cls.name);
    if (s.starts_with("for ")) {
      auto [key, range] = split(inside(s, "for ", '{'), " in ");
      auto [first, last] = split(range, " until ");
      int lo = integer(first), hi = integer(last);
      if (lo < 0 || hi <= lo || hi - lo > 65536)
        bad("invalid loop bounds", s);
      if (!vars.emplace(name(key), lo).second)
        bad("shadowed loop variable", key);
      stack.push_back({string(key), i, hi});
      continue;
    }
    if (s == "}") {
      if (stack.empty())
        bad("unmatched closing brace", cls.name);
      auto &frame = stack.back();
      if (!frame.var.empty()) {
        if (++vars.at(frame.var) < frame.limit) {
          i = frame.start;
        } else {
          vars.erase(frame.var);
          stack.pop_back();
        }
        continue;
      }
      stack.pop_back();
    } else if (s == "} else {") {
      if (stack.empty() || !stack.back().var.empty() || stack.back().hasElse)
        bad("unmatched else", cls.name);
      stack.back().hasElse = true;
    } else if (s.starts_with("when (") && s.ends_with(") {")) {
      stack.push_back({{}, i, 0});
    } else if (s.ends_with('{') || s.starts_with('}')) {
      bad("unsupported block", s);
    }
    if (s.find("${") == View::npos)
      cls.body.emplace_back(s);
    else
      cls.body.push_back(expand(s, vars));
  }
  if (!stack.empty())
    bad("unclosed block", cls.name);
}

inline void loadClass(const Lines &src, Class &cls,
                      const std::map<string, Type> &bundles) {
  if (src.size() < 2 || src.back() != "}")
    bad("invalid class body", cls.name);
  auto [id, base] = split(inside(src.front(), "class ", '{'), " as ");
  if (id != cls.name)
    bad("class name does not match include", id);
  cls.base = name(base);
  std::set<string> ports;
  size_t i = 1;
  for (; i + 1 < src.size(); ++i) {
    auto s = src[i];
    bool output = s.starts_with("output ");
    if (!output && !s.starts_with("input "))
      break;
    auto [key, spec] = split(s.substr(output ? 7 : 6), ":");
    if (!ports.insert(name(key)).second)
      bad("duplicate port", key);
    cls.ports += field(string(key), output) + type(spec, bundles, 0).encoded;
  }
  cls.ports = word(ports.size()) + cls.ports;
  unroll(src, i, cls);
  expandPLA(cls.body);
}

// Only the legacy source port and its reference tests load this schema.
inline void loadSchema(Program &program, const std::filesystem::path &dir) {
  program.annotations = compact(read(dir / "annotations.json"));
  loadBundles(lines(read(dir / "Bundles.nch")), program.bundles);
}

inline void loadProgram(Program &program, const std::filesystem::path &dir,
                        const std::set<string> &external) {
  loadSchema(program, dir);
  auto manifest = read(dir / (std::filesystem::exists(dir / "Main.nch")
                                  ? "Main.nch" : "LargeBoom.nch"));
  for (auto line : lines(manifest)) {
    auto [kind, arg] = split(line, " ");
    if (kind == "top") {
      if (!program.top.empty())
        bad("duplicate top", arg);
      program.top = name(arg);
      continue;
    }
    Class cls;
    if (kind == "include") {
      cls.name = name(arg);
      if (external.contains(cls.name))
        continue;
      loadClass(lines(read(dir / (cls.name + ".nch"))), cls, program.bundles);
    } else if (kind == "scala") {
      auto [id, args] = split(arg, "(");
      cls.name = cls.base = name(id);
      if (external.contains(cls.name))
        continue;
      args = inside(args, "", ')');
      while (!args.empty()) {
        auto comma = args.find(',');
        auto [key, value] = split(args.substr(0, comma), "=");
        if (!cls.params.emplace(name(key), integer(value)).second)
          bad("duplicate Scala parameter", key);
        if (comma == View::npos)
          break;
        args = trim(args.substr(comma + 1));
        if (args.empty())
          bad("trailing parameter comma", id);
      }
      cls.scala = read(dir / (cls.name + ".scala"));
      if (cls.scala.empty())
        bad("empty Scala file", id);
    } else
      bad("invalid manifest entry", line);
    if (!program.classes.try_emplace(cls.name, std::move(cls)).second)
      bad("duplicate class", line);
  }
  if (!external.contains(program.top) && !program.classes.contains(program.top))
    bad("missing top class", program.top);
}
} // namespace program_detail

inline Type parseType(std::string_view text,
                      const std::map<std::string, Type> &bundles) {
  return program_detail::type(text, bundles, 0);
}

// Resolve dontTouch after evaluating the generator (including Vec.tabulate
// and inherited Bundle members). Preserve the actual named hardware leaves.
inline void preserve(Program &program, const Class &cls,
                     const std::string &name, const std::string &type) {
  auto signal = parseType(type, program.bundles);
  auto &targets = program.directives[cls.name].preserve;
  for (auto &[field, _] : signal.leaves)
    targets.push_back(name + field);
}

inline Program::Program(const std::filesystem::path &dir,
                        const std::set<std::string> &external) {
  program_detail::loadProgram(*this, dir, external);
}
} // namespace native
