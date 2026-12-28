#pragma once
#include "generator.h"

namespace native::upstream {
// Evaluate a Scala source set directly. Constructor arguments use their source
// names. Other entries bind inherited parameters (including dotted records).
Program interpret(const std::vector<std::filesystem::path> &files,
                  const std::string &top,
                  const std::map<std::string, int> &params = {});
// Emit a submodule in an existing design. Named children may be supplied by
// other frontends. Their argument-free constructors import their actual ports.
void buildInterpreted(Program &,
                      const std::vector<std::filesystem::path> &files,
                      const std::string &top,
                      const std::map<std::string, int> &params = {},
                      const std::map<std::string, std::string> &modules = {});
void rocketFrontendClasses(std::set<string> &, const Boundary &);
void buildRocketFrontend(Program &, const Tree &, const Boundary &,
                         const Value &tile);
void buildRocketCore(Program &, const Tree &, const Boundary &,
                     const Value &tile);
} // namespace native::upstream
