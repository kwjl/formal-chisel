#pragma once
#include "generator.h"

namespace native::upstream {
void arraysClasses(std::set<string> &, const Boundary &);
void buildArrays(Program &, const Tree &, const Boundary &, const Value &tile);
} // namespace native::upstream
