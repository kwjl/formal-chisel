#pragma once
#include "generator.h"
#include <cstdint>
#include <variant>

namespace native::upstream {
// Evaluate a Scala source set directly. Constructor arguments use their source
// names. Other entries bind inherited parameters (including dotted records).
Program interpret(const std::vector<std::filesystem::path> &files,
                  const std::string &top,
                  const std::map<std::string, int> &params = {},
                  const std::map<string, vector<int64_t>> &sequences = {});
// The artifact contains declarations and executable generator syntax. There
// are no baked parameter values, hardware instances, or references to sources.
void compileModuleGenerator(const vector<fs::path> &files, const string &top,
                            const fs::path &out);
// Describe explicit Scala constructor inputs without evaluating defaults.
string moduleGeneratorSignature(const fs::path &artifact);
Program
runModuleGenerator(const fs::path &artifact,
                   const std::map<string, int> &params,
                   const std::map<string, vector<int64_t>> &sequences = {});
// Import externally elaborated Chisel types and child modules. Arguments
// are Scala integer values or Chisel data type names. Constructors with a
// mismatched argument list fail before a child is instantiated.
struct LinkedClass {
  string key;
  vector<std::variant<int, string>> arguments;
};
// Elaborate a family of specializations together. The source set, decoded
// payloads and constructor cache belong to this invocation alone.
void buildTemplates(Program &, const fs::path &, const string &name,
                    const vector<LinkedClass> &instances,
                    const vector<fs::path> &dependencies = {},
                    bool splitMemoryWrites = false);

struct LinkContext {
  std::map<string, LinkedClass> types, modules;
  std::set<string> traits, implicits;
  // Chisel drops absent Option fields from its layout. Restore their
  // Scala Option wrapper on reads of imported Bundle fields.
  std::map<string, std::set<string>> optionalFields;
  bool sourceNames = false;
  string symbol;
  vector<fs::path> dependencies;
  // Import text parameters and a method body from its declaring class.
  std::map<string, string> text;
  struct Method {
    fs::path file;
    string owner, name;
    bool etaExpand = true; // adapt parameterless def to a () => T argument
  };
  vector<Method> methods;
  // Include source locations in emitted Chisel assertion diagnostics.
  bool sourceLocations = false;
};
void buildLinked(Program &, const fs::path &file, const string &top,
                 const std::map<string, int> &params, const LinkContext &links);
// Supply several valid specializations for the same Scala constructor.
// Resolve the overload using actual argument values and Chisel layouts.
void buildLinked(Program &, const fs::path &file, const string &top,
                 const std::map<string, int> &params, const LinkContext &links,
                 const std::map<string, vector<LinkedClass>> &families);
// A negotiated node exposes ordered (Data, edge parameters) tuples to its
// LazyModuleImp. The parent owns the auto ports and edge wires.
struct BoundEdge {
  string wire, type;
  std::map<string, int> params;
};
struct BoundNode {
  vector<BoundEdge> in, out;
};
// Additional source declarations, Scala values in the outer constructor,
// and externally elaborated child specializations for a LazyModuleImp.
struct DiplomacyContext {
  vector<fs::path> sources;
  std::map<string, LinkedClass> values;
  std::map<string, vector<LinkedClass>> modules;
  // Optional fields omitted from imported child port layouts.
  std::map<string, std::set<string>> absent;
  // Fields outside the negotiated record that have a fresh, zero-valued
  // WireDefault fallback. Bind by path to support distinct edge shapes.
  std::map<string, string> zeroDefaults;
};
void interpretDiplomacyBody(Module &, const fs::path &file, const string &outer,
                            const string &impl,
                            const std::map<string, BoundNode> &nodes,
                            const DiplomacyContext &context);
void interpretDiplomacyBody(Module &, const fs::path &file, const string &outer,
                            const string &impl,
                            const std::map<string, BoundNode> &nodes,
                            const DiplomacyContext &context,
                            const std::map<string, vector<int>> &unusedSources);
void interpretDiplomacyBody(Module &, const fs::path &file, const string &outer,
                            const string &impl,
                            const std::map<string, BoundNode> &nodes);
// Emit a submodule in an existing design. Named children may be supplied by
// other frontends. Their argument-free constructors import their actual ports.
void buildInterpreted(Program &,
                      const std::vector<std::filesystem::path> &files,
                      const std::string &top,
                      const std::map<std::string, int> &params = {},
                      const std::map<std::string, std::string> &modules = {});
// Evaluate the leading val io = IO(...) of a source class whose body is
// handled by another evaluator. Return the resulting Bundle type name.
string interpretIO(Program &, const fs::path &, const string &top,
                   const std::map<string, int> &params,
                   const std::set<string> &imports);
void rocketFrontendClasses(std::set<string> &, const Boundary &);
void buildRocketFrontend(Program &, const Tree &, const Boundary &,
                         const Value &tile);
void buildRocketCore(Program &, const Tree &, const Boundary &,
                     const Value &tile);
} // namespace native::upstream
