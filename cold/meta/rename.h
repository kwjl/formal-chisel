#pragma once
#include "generator.h"
#include <functional>

namespace native::upstream::rename_decode {
struct WideTerm {
  string pattern, outputs;
  int index;
};
vector<WideTerm> minimizeWide(const std::map<string, string> &rows,
                              const string &defaults, unsigned width);
uint32_t improveHash(uint32_t h);
struct Term {
  string pattern;
  uint64_t outputs;
  int index;
};
struct Table {
  vector<Term> terms;
  string defaults;
};
struct Case {
  std::map<string, string> rows;
  Table table;
};
Table minimize(const std::map<string, string> &rows, const string &defaults);
} // namespace native::upstream::rename_decode
namespace native::upstream {
void buildDCache(Program &, const Tree &, const Boundary &, const Value &);
void renameClasses(std::set<string> &, const Boundary &);
void buildRename(Program &, const Tree &, const Boundary &, const Value &tile,
                 vector<rename_decode::Case> *proofs = nullptr,
                 const std::function<void()> &linkChildren = {});
} // namespace native::upstream
