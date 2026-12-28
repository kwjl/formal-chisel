#pragma once
#include "generator.h"
namespace native::upstream {
void protectionClasses(std::set<string> &, const Value &core);
void buildProtection(Program &, const Tree &, const Boundary &,
                     const Value &core);
} // namespace native::upstream
