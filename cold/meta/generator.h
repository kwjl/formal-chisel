#pragma once
#include "api.h"
#include "config.h"
#include "diplomacy.h"
#include "scala.h"
#include <set>

namespace native::upstream {
using diplomacy::Boundary;
using ::meta::Config;
using ::meta::Value;
using std::to_string;

// Native generator intrinsics shared between the Scala-backed constructors and
// the library implementations. Every call goes through the same type and
// statement compiler.
struct Module {
  Program &program;
  Class &cls;
  Module(Program &p, Class &target) : program(p), cls(target) {}
  Module(Program &p, const string &key, const string &name, const string &port,
         const string &type, bool clocked = true, bool top = false,
         bool raw = false)
      : program(p), cls(p.classes.at(key)) {
    using namespace program_detail;
    cls.base = name;
    cls.ports = word(clocked ? 3 : 1);
    if (clocked) {
      cls.ports += field("clock", false) + char(3);
      cls.ports += field("reset", false) +
                   parseType(top ? "U1" : "Reset", p.bundles).encoded;
    }
    cls.ports += field(port, true) + parseType(type, p.bundles).encoded;
    if (!clocked && !raw) {
      def("childClock", "Wire(Clock)");
      def("childReset", "Wire(Reset)");
      def("_childClock_T", "asClock(0.U(1.W))");
      assign("childClock", "_childClock_T");
      assign("childReset", "DontCare");
    }
  }
  void emit(const string &s) { cls.body.push_back(s); }
  void def(const string &name, const string &rhs) {
    emit("val " + name + " = " + rhs);
  }
  void assign(const string &lhs, const string &rhs) {
    emit(lhs + " := " + rhs);
  }
  void connect(const string &type, const string &dst, const string &src) {
    emit("connect(" + type + ", " + dst + ", " + src + ")");
  }
  // BiConnect treats bits as one aggregate and reverses the ready path.
  void connectReadyValid(const string &dst, const string &src) {
    assign(dst + ".bits", src + ".bits");
    assign(dst + ".valid", src + ".valid");
    assign(src + ".ready", dst + ".ready");
  }
  void instantiate(const string &name, const string &type,
                   bool clocked = true) {
    if (!program.classes.contains(type))
      throw std::runtime_error("unavailable module " + type);
    def(name, "Module(" + type + ")");
    if (clocked) {
      assign(name + ".clock", "clock");
      assign(name + ".reset", "reset");
    }
  }
  void wire(const string &name, const string &type,
            const string &init = "DontCare") {
    def(name, "Wire(" + type + ")");
    for (const auto &[path, _] : parseType(type, program.bundles).leaves)
      assign(name + path, init);
  }
  void identity(const string &name, const string &type) {
    wire(name + "Out", type);
    wire(name + "In", type);
    assign(name + "Out", name + "In");
  }
};

inline string bits(unsigned n) { return "U" + to_string(n); }
inline string vec(unsigned n) { return "Vec(" + to_string(n) + ", U1)"; }
inline string numbered(const string &s, unsigned i) {
  return i == 0 ? s : s + "_" + to_string(i);
}
inline string index(const string &s, unsigned i) {
  return s + "[" + to_string(i) + "]";
}
// Standard channels are generated from their actual element type on demand.
inline const Type &aggregate(Program &p, const string &key) {
  auto found = p.bundles.find(key);
  if (found != p.bundles.end())
    return found->second;
  if (!key.starts_with("Valid_") && !key.starts_with("DecoupledIO_"))
    throw std::runtime_error("unknown aggregate " + key);
  auto element = key.substr(key.find('_') + 1);
  if (element.starts_with("Valid_") || element.starts_with("DecoupledIO_"))
    aggregate(p, element);
  return p.bundles.emplace(key, parseType(key, p.bundles)).first->second;
}
inline void record(Program &p, const string &name,
                   const vector<string> &fields) {
  program_detail::RecordBuilder builder;
  for (auto &field : fields) {
    auto t = program_detail::split(field, ":").second;
    while (t.starts_with("Vec("))
      t = program_detail::split(program_detail::inside(t, "Vec(", ')'), ",")
              .second;
    if (t.starts_with("Valid_") || t.starts_with("DecoupledIO_"))
      aggregate(p, string(t));
    builder.append(field, p.bundles);
  }
  std::move(builder).publish(name, p.bundles);
}
inline string readSource(const fs::path &file) {
  return program_detail::read(file);
}
inline void require(bool cond, const string &why) {
  if (!cond)
    throw std::runtime_error(why);
}
struct Tree {
  fs::path boom, rocket, hardfloat, chisel;
  fs::path shuttle() const {
    return rocket.parent_path().parent_path().parent_path().parent_path() /
           "shuttle/src/main/scala";
  }
  explicit Tree(const fs::path &sources)
      : boom(sources / "boom/src/main/scala/v4"),
        rocket(sources / "rocket-chip/src/main/scala"),
        hardfloat(sources / "hardfloat/hardfloat/src/main/scala"),
        chisel(sources / "chisel/src/chisel3") {}
};

void bufferClasses(std::set<string> &, const Boundary &);
void buildBuffers(Program &, const Tree &, const Boundary &);
string bankIO(Program &, Scala &, const std::map<string, int> &widths);
void bankBase(Module &, Scala &, unsigned fetchBytes, unsigned bankBytes);
void buildPredictor(Program &, const Tree &, const Value &core,
                    int addressWidth);
void buildCompressed(Program &, const Tree &, const Value &core);
void buildCompressed(Program &, const Tree &, const Value &core,
                     const fs::path &caller);
void buildUnits(Program &, const Tree &, const Value &core);
void buildTile(Program &, const Tree &, const Boundary &, const Value &params);
} // namespace native::upstream
