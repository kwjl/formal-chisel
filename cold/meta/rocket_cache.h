#pragma once
#include "generator.h"

namespace native::upstream {
void buildRocketCache(Program &, const Tree &, const Boundary &,
                      const Value &tile);
}
