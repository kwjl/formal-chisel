#pragma once

#include "../native/scala.h"
#include <algorithm>
#include <cctype>
#include <memory>
#include <stdexcept>
#include <vector>

namespace native::upstream {
using std::string;
using std::string_view;
using std::vector;

// Token cursor for the source-level module and connection statements.
// Patterns go through the same lexer as the input, so layout and comments
// don't affect evaluation. Only selected declarations are evaluated.
class Scala {
  // Backtracking and loop bodies copy a cursor, never a whole Scala file.
  // Ownership is local to one compilation, even when the source was temporary.
  std::shared_ptr<const vector<string>> tokens;
  size_t pos = 0;

  bool matches(const vector<string> &p) const {
    return p.size() <= tokens->size() - pos &&
           std::equal(p.begin(), p.end(), tokens->begin() + pos);
  }

public:
  explicit Scala(string_view source)
      : tokens(std::make_shared<const vector<string>>(scalaTokens(source))) {}
  [[noreturn]] void fail(const string &why) const {
    string near;
    for (size_t i = pos; i < std::min(tokens->size(), pos + 10); ++i)
      near += " " + (*tokens)[i];
    throw std::runtime_error(why + " near" +
                             (near.empty() ? " end of source" : near));
  }
  bool take(string_view pattern) {
    auto p = scalaTokens(pattern);
    if (!matches(p))
      return false;
    pos += p.size();
    return true;
  }
  void expect(string_view pattern) {
    if (!take(pattern))
      fail("expected " + string(pattern));
  }
  void seek(string_view pattern) {
    auto p = scalaTokens(pattern);
    while (!matches(p)) {
      if (pos == tokens->size())
        fail("missing " + string(pattern));
      ++pos;
    }
    pos += p.size();
  }
  string_view peek() const {
    return pos < tokens->size() ? string_view((*tokens)[pos]) : string_view();
  }
  string next() {
    if (pos == tokens->size())
      fail("unexpected end");
    return (*tokens)[pos++];
  }
  string id() {
    auto s = next();
    if (s.empty() ||
        !(std::isalpha(static_cast<unsigned char>(s[0])) || s[0] == '_'))
      fail("expected identifier");
    return s;
  }
  string ref() {
    string s = id();
    while (take("."))
      s += "." + id();
    return s;
  }
  void skipBlock() {
    expect("{");
    size_t depth = 1;
    while (depth) {
      auto t = next();
      if (t == "{")
        ++depth;
      if (t == "}")
        --depth;
    }
  }
  string before(string_view marker) {
    auto p = scalaTokens(marker);
    string result;
    while (!matches(p)) {
      auto token = next();
      if (!result.empty())
        result += " ";
      result += token;
    }
    return result;
  }
};
} // namespace native::upstream
