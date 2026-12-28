#pragma once
#include "interpreter.h"

namespace native::upstream {
void arbiters(Program &, const Tree &, const vector<LinkedClass> &);
void fibonacci(Program &, const Tree &, const vector<LinkedClass> &);
struct Library {
  std::set<string> keys;
  Library(const Tree &, const Boundary &, const Value &tile);
  void build(Program &, const Tree &, const Value &tile) const;

private:
  std::map<string, LinkedClass> arbiters, queues;
};
} // namespace native::upstream
