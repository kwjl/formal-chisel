#pragma once
#include "generator.h"
namespace native::upstream {
void collapsingClasses(std::set<string> &, const Boundary &);
void buildCollapsing(Program &, const Tree &, const Boundary &, const Value &);
} // namespace native::upstream
