#pragma once
#include "generator.h"

namespace native::upstream {
// Evaluate inherited defaults and the body of a branch-aware functional unit.
void functionalStatements(Program &, const Tree &, const string &name,
                          Scala &defaults, Scala &body);
void branchClasses(std::set<string> &, const Boundary &);
void buildBranch(Program &, const Tree &, const Boundary &,
                 const Value &tileParams);
} // namespace native::upstream
