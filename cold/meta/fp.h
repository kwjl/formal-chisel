#pragma once
#include "generator.h"
namespace native::upstream {
void fpClasses(std::set<string> &, const Value &core);
void buildFP(Program &, const Tree &, const Value &core);
} // namespace native::upstream
