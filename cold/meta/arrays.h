#pragma once
#include "generator.h"

namespace native::upstream {
void buildPMA(Program &, const Tree &, const Boundary &);
void arraysClasses(std::set<string> &, const Boundary &);
void buildArrays(Program &, const Tree &, const Boundary &, const Value &tile);
} // namespace native::upstream
