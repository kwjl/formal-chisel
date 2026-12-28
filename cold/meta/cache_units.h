#pragma once
#include "generator.h"

namespace native::upstream {
// Emit Rocket helper expressions in the caller's Chisel naming scope.
string cacheIntrinsic(Module &m, const Tree &tree, const Boundary &b,
                      const Value &tile, std::map<string, unsigned> &names,
                      const string &fn, const string &sc,
                      const vector<string> &args, const string &bind = "");
void cacheUnitClasses(std::set<string> &, const Boundary &);
void buildCacheUnits(Program &, const Tree &, const Boundary &,
                     const Value &tile);
} // namespace native::upstream
