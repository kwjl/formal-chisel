#pragma once
#include "generator.h"
#include <unordered_map>

namespace native::upstream {
// Decode the ABI of a linked child instance or imported payload. The parent
// elaborator needs field types and directions but never visits child commands.
struct LinkedTypes {
  struct Field {
    string name, type;
    bool flip;
  };
  explicit LinkedTypes(const Program &program) : program(program) {
    for (auto &[key, type] : program.bundles) {
      auto [it, inserted] = names.emplace(type.encoded, key);
      if (!inserted && key.size() < it->second.size())
        it->second = key;
    }
  }
  vector<Field> ports(const string &childClass) const {
    return unpack(program.classes.at(childClass).ports);
  }
  vector<Field> fields(const string &bundle) const {
    std::string_view encoded = program.bundles.at(bundle).encoded;
    require(byte(encoded) == 6, "expected bundle " + bundle);
    return unpack(encoded);
  }

private:
  const Program &program;
  std::unordered_map<std::string_view, string> names;
  static unsigned byte(std::string_view &s) {
    require(!s.empty(), "truncated linked type");
    unsigned value = static_cast<unsigned char>(s.front());
    s.remove_prefix(1);
    return value;
  }
  static uint32_t word(std::string_view &s) {
    uint32_t n = 0;
    for (int i = 0; i < 4; ++i)
      n = n * 256 + byte(s);
    return n;
  }
  static string fieldName(std::string_view &s) {
    auto n = word(s);
    require(n <= s.size(), "truncated linked field name");
    auto name = s.substr(0, n);
    s.remove_prefix(n);
    return string(name);
  }
  string type(std::string_view &s, int depth = 0) const {
    require(depth <= 64, "nested linked type");
    auto start = s;
    auto tag = byte(s);
    if (tag == 1 || tag == 2) {
      auto width = word(s);
      return string(tag == 1 ? "U" : "S") +
             (width == UINT32_MAX ? "" : to_string(width));
    }
    if (tag == 3)
      return "Clock";
    if (tag == 4)
      return "Reset";
    if (tag == 5)
      return "AsyncReset";
    if (tag == 7) {
      auto n = word(s);
      return "Vec(" + to_string(n) + ", " + type(s, depth + 1) + ")";
    }
    require(tag == 6, "invalid linked type");
    auto n = word(s);
    for (unsigned i = 0; i < n; ++i) {
      fieldName(s);
      byte(s);
      type(s, depth + 1);
    }
    auto key = names.find(start.substr(0, start.size() - s.size()));
    require(key != names.end(), "unnamed linked type");
    return key->second;
  }
  vector<Field> unpack(std::string_view s) const {
    vector<Field> result;
    auto n = word(s);
    for (unsigned i = 0; i < n; ++i) {
      auto name = fieldName(s);
      bool flip = byte(s);
      result.push_back({name, type(s), flip});
    }
    require(s.empty(), "trailing linked type data");
    return result;
  }
};
} // namespace native::upstream
