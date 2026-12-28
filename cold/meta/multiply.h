#pragma once
#include "generator.h"

namespace native::upstream {
void buildPipelinedMultiplier(Program &, const Tree &, unsigned width,
                              unsigned latency);
void multiplyClasses(std::set<string> &, const Boundary &);
void buildMultiply(Program &, const Tree &, const Boundary &,
                   const Value &tile);
} // namespace native::upstream
