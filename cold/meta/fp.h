#pragma once
#include "generator.h"
namespace native::upstream {
void fpClasses(std::set<string> &, const Value &core, bool smallDiv = true);
void buildFP(Program &, const Tree &, const Value &core, bool smallDiv = true);
void buildFP(Program &, const Tree &, const Value &core, bool smallDiv,
             const fs::path &shuttle);
} // namespace native::upstream
