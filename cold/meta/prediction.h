#pragma once
#include "generator.h"

namespace native::upstream {
void predictionClasses(std::set<string> &, const Boundary &);
void buildPrediction(Program &, const Tree &, const Boundary &,
                     const Value &tile);
} // namespace native::upstream
