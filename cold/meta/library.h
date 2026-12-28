#pragma once
#include "generator.h"

namespace native::upstream {
void arbiter(Program &, const string &key, const string &payload, unsigned n);
void fibonacci(Program &, const string &key, unsigned n);
void libraryClasses(std::set<string> &, const Boundary &);
void buildLibrary(Program &, const Tree &, const Boundary &,
                  const Value &tileParams);
} // namespace native::upstream
