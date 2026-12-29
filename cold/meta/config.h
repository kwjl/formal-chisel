#pragma once

#include <filesystem>
#include <map>
#include <string>
#include <string_view>
#include <vector>

namespace meta {
// Product values retain their Scala constructor name. Sequences have items,
// Some(v) is represented by v, None by the empty product named None.
struct Value {
  std::string type;
  std::map<std::string, Value> fields;
  std::vector<Value> items;
  int asInt() const;
  bool asBool() const;
  const std::string &asString() const;
  const Value &at(const std::string &) const;
  std::string json() const;

  Value() = default;
  explicit Value(std::string name);
  static Value integer(int);
  static Value boolean(bool);
  static Value string(std::string);

private:
  void appendJson(std::string &out) const;
  int number = 0;
  std::string text;
};

struct Config {
  std::vector<Value> tiles;
  int numTiles, beatBytes, cacheBlockBytes, hartBits;
  bool monitorsEnabled;
  int memoryTransactions = 8;
};

// The path contains the pinned boom/ and rocket-chip/ source roots. Explicit
// Config fragments take priority over these terminal parameter defaults.
Config evaluate(const std::filesystem::path &sources,
                std::string_view expression, int beatBytes = 16,
                int cacheBlockBytes = 64, int hartBits = 10,
                bool boomV3 = false);
} // namespace meta
