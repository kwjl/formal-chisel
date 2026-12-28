// Position-independent generator input for the native CDE/Chisel frontend.
// FCUPIR01 stores paths relative to the generator root and two trees: the
// shared Scala grammar and (for Config units) the CDE grammar. Preserve the
// lexical spelling for helpers that still match slices or emit diagnostics.
// No parameters, elaborated modules, connections or RTL are materialized.
#pragma once

#include <cstdint>
#include <filesystem>
#include <fstream>
#include <map>
#include <memory>
#include <mutex>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace native::library_ir {
using std::string;
using std::string_view;
using std::vector;
using std::filesystem::path;

constexpr string_view magic = "FCUPIR01";
constexpr size_t maxBytes = 256U << 20, maxSource = 16U << 20;
constexpr unsigned maxFiles = 10000, maxDepth = 256;

[[noreturn]] inline void fail(const string &s) {
  throw std::runtime_error("native generator library: " + s);
}

// Unsigned base-128 lengths and line numbers. All strings are length-prefixed.
inline void put(string &out, size_t n) {
  if (n > maxBytes)
    fail("oversized field");
  while (n >= 128) {
    out += char(128 | (n & 127));
    n >>= 7;
  }
  out += char(n);
}
inline void put(string &out, string_view text) {
  put(out, text.size());
  out += text;
}

struct Reader {
  string_view rest;
  unsigned number() {
    unsigned n = 0;
    for (unsigned shift = 0; shift <= 28; shift += 7) {
      if (rest.empty())
        fail("truncated length");
      auto b = static_cast<unsigned char>(rest.front());
      rest.remove_prefix(1);
      if (shift == 28 && b > 1)
        fail("invalid length");
      n |= (b & 127u) << shift;
      if (!(b & 128))
        return n;
    }
    fail("invalid number");
  }
  string_view take(size_t n) {
    if (n > rest.size())
      fail("truncated record");
    auto result = rest.substr(0, n);
    rest.remove_prefix(n);
    return result;
  }
  string_view bytes() { return take(number()); }
  void finish() const {
    if (!rest.empty())
      fail("trailing data");
  }
};

inline void checkPath(string_view key) {
  if (key.empty() || key.size() > 4096 || key.front() == '/' ||
      key.back() == '/' || key.find('\0') != key.npos ||
      key.find('\\') != key.npos || key.find(':') != key.npos)
    fail("invalid path");
  while (!key.empty()) {
    auto n = key.find('/');
    auto part = key.substr(0, n);
    if (part.empty() || part == ".." || part == ".")
      fail("non-local path");
    if (n == key.npos)
      break;
    key.remove_prefix(n + 1);
  }
}

inline string readFile(const path &file, size_t limit) {
  std::ifstream in(file, std::ios::binary | std::ios::ate);
  auto size = in.tellg();
  if (size < 0 || size_t(size) > limit)
    fail("missing or oversized file " + file.string());
  string bytes(size_t(size), '\0');
  if (!in.seekg(0).read(bytes.data(), size))
    fail("cannot read " + file.string());
  return bytes;
}

struct Unit {
  string_view text, syntax, config;
  // The Scala pattern evaluator uses a flat cursor over the same syntax.
  // Share that projection across parallel constructor invocations.
  mutable std::once_flag once;
  mutable std::shared_ptr<const vector<string>> flat;
};

struct Library {
  string root, data;
  std::map<string, Unit, std::less<>> units;
  std::unordered_map<string_view, const Unit *> byText;
};
// The native tool installs a single immutable library before starting workers.
inline std::unique_ptr<Library> active;

inline const Unit *lookup(const path &file) {
  if (!active)
    return nullptr;
  auto normalized = file.lexically_normal();
  string_view name = normalized.native();
  if (!name.starts_with(active->root)) {
    if (file.native().starts_with(active->root))
      fail("path escaped the virtual root");
    return nullptr;
  }
  name.remove_prefix(active->root.size());
  auto it = active->units.find(name);
  if (it == active->units.end())
    fail("missing unit " + string(name));
  return &it->second;
}

inline bool hasDirectory(const path &dir) {
  if (active) {
    auto name = dir.lexically_normal().string() + "/";
    if (name.starts_with(active->root)) {
      name.erase(0, active->root.size());
      auto it = active->units.lower_bound(name);
      return it != active->units.end() && it->first.starts_with(name);
    }
  }
  return std::filesystem::exists(dir);
}

// Scala instructions point into the source spelling by relative offset,
// length and line delta. A group carries its child count. Closing delimiters
// are implicit. The CDE lexer has a different set of composite operators.
inline char closeOf(string_view token) {
  return token == "(" ? ')' : token == "[" ? ']' : token == "{" ? '}' : 0;
}

struct Syntax : Reader {
  string_view text;
  unsigned line = 1;
  template <typename Sink> void group(Sink &sink, unsigned depth = 0) {
    unsigned count = number();
    if (depth > maxDepth || count > rest.size() / 3)
      fail("invalid syntax group");
    for (unsigned i = 0; i < count; ++i) {
      auto skip = number(), length = number(), delta = number();
      if (skip >= text.size() || !length || length > text.size() - skip ||
          delta > maxSource - line)
        fail("invalid token span");
      auto token = text.substr(skip, length);
      text.remove_prefix(skip + length);
      line += delta;
      auto close = closeOf(token);
      sink.begin(token, line, close);
      if (close) {
        group(sink, depth + 1);
        sink.end(close);
      }
    }
  }
};

// Defined with the corresponding lexers. Keeping compilation separate from
// loading lets each frontend's unit tests continue linking independently.
string compileSyntax(string_view text);
string compileConfig(string_view key, string_view text);
} // namespace native::library_ir

namespace native {
void compileUpstreamLibrary(
    const std::filesystem::path &root, const std::filesystem::path &out,
    const std::map<std::string, std::filesystem::path> &extra = {});
void loadUpstreamLibrary(const std::filesystem::path &artifact,
                         const std::filesystem::path &virtualRoot);
} // namespace native
