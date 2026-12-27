#pragma once

#include "generator.h"

namespace native::upstream {
// Build after buildBuffers, which materializes channel and payload types
// for all negotiated widths.
void networkClasses(std::set<string> &, const Boundary &);
void buildNetwork(Program &, const Tree &, const Boundary &,
                  const Value &tileParams);
} // namespace native::upstream
