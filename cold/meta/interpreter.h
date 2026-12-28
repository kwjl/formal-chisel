#pragma once
#include "generator.h"
#include <variant>

namespace native::upstream {
// Evaluate a Scala source set directly. Constructor arguments use their source
// names. Other entries bind inherited parameters (including dotted records).
Program interpret(const std::vector<std::filesystem::path> &files,
                  const std::string &top,
                  const std::map<std::string, int> &params = {});
// Import externally elaborated Chisel types and child modules. Arguments
// are Scala integer values or Chisel data type names. Constructors with a
// mismatched argument list fail before a child is instantiated.
struct LinkedClass {
  string key;
  vector<std::variant<int, string>> arguments;
};
struct LinkContext {
  std::map<string, LinkedClass> types, modules;
  std::set<string> traits, implicits;
};
void buildLinked(Program &, const fs::path &file, const string &top,
                 const std::map<string, int> &params, const LinkContext &links);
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
