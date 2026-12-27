#pragma once
#include "generator.h"
namespace native::upstream {
void issueClasses(std::set<string> &, const Boundary &);
void buildIssue(Program &, const Tree &, const Boundary &,
                const Value &tileParams);
} // namespace native::upstream
