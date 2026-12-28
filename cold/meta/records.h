#pragma once

#include "generator.h"

namespace native::upstream {
using Records = std::map<string, vector<string>>;

void interfaceTypes(Records &, const Tree &, const Boundary &, const Value &);
void boomTypes(Records &, const Tree &, const Boundary &, const Value &);
void resolveTypes(Program &, const Records &);
void elaborateTypes(Program &, const Tree &, const Boundary &, const Value &);
} // namespace native::upstream
