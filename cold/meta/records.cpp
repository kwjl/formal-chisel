#include "records.h"
#include "bundle_eval.h"
#include <future>

namespace native::upstream {
namespace {
using namespace elab;
// Table of field declarations, elaborated before the imperative constructor
// bodies. Parent traits add fields before the concrete class, just as in
// Chisel's Bundle plugin. Scopes use source names, not field positions.
struct Constructors {
  Layout layout;
  std::map<string, Code> mixins;
  explicit Constructors(Records &out, Widths args)
      : layout(out, std::move(args)) {}

  void build(Code scope, const string &cls, const string &id = "",
             const vector<int> &args = {}) {
    auto l = layout;
    l.parameterize(scope, cls, args);
    l.publish(id.empty() ? cls : id, l.members(scope, cls, mixins));
  }

  // Resolve an IO generator using the same rules as a named Bundle.
  void io(Code root, const string &cls, const string &name, Widths params,
          std::map<string, string> aliases = {}) {
    auto l = layout;
    for (auto &[key, n] : params)
      l.env[key] = n;
    l.aliases = std::move(aliases);
    l.anonymous = {name};
    auto value = l.data(definition(classBody(root, cls), "io"));
    require(value == name, "unexpected IO declaration for " + cls);
  }
};

int constant(const fs::path &file, const string &name) {
  Scala s(readSource(file));
  s.seek("val " + name + " =");
  return number(s.next());
}

void arithmeticTypes(Records &out, const Tree &tree, const Boundary &,
                     const Value &tile) {
  bool rocket = tile.type == "RocketTileParams";
  const auto &core = tile.at("core");
  auto r = tree.rocket / "rocket";
  auto xlen = core.at("xLen").asInt();
  auto fpu = tree.rocket / "tile/FPU.scala";
  auto rm = constant(fpu, "RM_SZ");
  Constructors c(out, {{"xLen", xlen},
                       {"fLen", core.at("fpu").at("fLen").asInt()},
                       {"FPConstants.RM_SZ", rm},
                       {"tile.FPConstants.RM_SZ", rm},
                       {"FPConstants.FLAGS_SZ", constant(fpu, "FLAGS_SZ")},
                       {"SZ_ALU_FN", constant(r / "ALU.scala", "SZ_ALU_FN")},
                       {"SZ_DW", constant(r / "Consts.scala", "SZ_DW")}});
  Source fs(fpu);
  c.mixins["HasFPUCtrlSigs"] = fs.root;
  for (auto cls : {"FPUCtrlSigs", "FPInput", "IntToFPInput", "FPResult"})
    c.build(fs.root, cls);
  c.build(classBody(fs.root, "FPToInt"), "Output");
  Source raw(tree.hardfloat / "common.scala");
  for (auto [format, alias] :
       {std::pair{"D", "RawFloat_2"}, std::pair{"S", "RawFloat_3"}}) {
    Scala s(readSource(fpu));
    s.seek("val " + string(format) + "=new FType(");
    auto exp = number(s.next());
    s.expect(",");
    auto sig = number(s.next());
    s.expect(")");
    c.build(raw.root, "RawFloat", alias, {exp, sig});
  }

  Source mul(r / "Multiplier.scala");
  Reader ctor{classDecl(mul.root, "MulDiv")};
  auto params = ctor.need("(");
  auto xpos = find(params, "nXpr");
  require(xpos < params.size(), "MulDiv missing nXpr");
  auto tag = c.layout;
  tag.bindFormals(params.subspan(xpos), "MulDiv", {});
  auto n = tag.env.at("nXpr");
  for (auto name : {"MultiplierReq", "MultiplierResp", "MultiplierIO"})
    c.build(mul.root, name, "", {xlen, width(n)});
  c.build(Source(r / "Frontend.scala").root, "FrontendPerfEvents");
  c.io(Source(r / "AMOALU.scala").root, "AMOALU", "AMOALUIO",
       {{"operandBits", xlen}, {"M_SZ", constant(r / "Consts.scala", "M_SZ")}});
  if (rocket)
    return;
  c.layout.env["CSR.ADDRSZ"] = constant(r / "CSR.scala", "ADDRSZ");
  Source uop(tree.boom / "common/micro-op.scala");
  c.mixins["HasBoomUOP"] = uop.root;
  auto units = tree.boom / "exu/execution-units";
  c.build(Source(units / "execution-unit.scala").root, "CSRResp");
  c.build(Source(units / "fpu.scala").root, "FpuReq");
  Source fu(units / "functional-unit.scala");
  auto unit = [&](string name, bool alu, bool fcsr) {
    c.io(fu.root, "FunctionalUnit", name,
         {{"isAluUnit", alu}, {"needsFcsr", fcsr}},
         {{"FuncUnitReq", fcsr ? "FuncUnitReq_2" : "FuncUnitReq"},
          {"ExeUnitResp", fcsr ? "ExeUnitResp" : "ExeUnitResp_2"}});
  };
  unit("Bundle_36", true, false);
  unit("Bundle_43", false, true);
}

// Resolve forward references only after collecting declarations from all
// source files. Each input is a Scala type expression, including nested
// Valid/Decoupled or vectors. Width and direction are properties of the
// element, independent of source file or construction order.
struct Resolve {
  Program &program;
  const Records &records;
  std::set<string> building;
  // Input/Output remove all nested flips. Construct a separate view, leaving
  // the original type available for bidirectional and Flipped connections.
  string need(string_view t, bool passive = false, unsigned depth = 0) {
    using namespace program_detail;
    t = trim(t);
    require(!t.empty() && depth < 128, "invalid or deeply nested aggregate");
    if (t.starts_with("Passive("))
      return need(inside(t, "Passive(", ')'), true, depth + 1);
    if (t.starts_with("Vec(")) {
      auto [n, item] = program_detail::split(inside(t, "Vec(", ')'), ",");
      return "Vec(" + string(n) + ", " + need(item, passive, depth + 1) + ")";
    }
    auto &types = program.bundles;
    auto it = records.find(string(t));
    bool channel = t.starts_with("Valid_") || t.starts_with("DecoupledIO_");
    if (it == records.end() && !channel)
      return string(t); // parseType validates the ground type below
    auto key = passive ? "Passive(" + string(t) + ")" : string(t);
    if (types.contains(key))
      return key;
    require(building.insert(key).second, "recursive Bundle " + key);
    try {
      RecordBuilder builder;
      auto add = [&](string_view name, string_view item, bool flip = false) {
        auto element = need(item, passive, depth + 1);
        builder.append(name, flip && !passive, parseType(element, types));
      };
      if (it != records.end()) {
        for (auto &field : it->second) {
          auto [name, item] = program_detail::split(field, ":");
          bool flip = name.starts_with("flip ");
          if (flip)
            name.remove_prefix(5);
          add(name, item, flip);
        }
      } else {
        if (t.starts_with("DecoupledIO_"))
          add("ready", "U1", true);
        add("valid", "U1");
        add("bits", t.substr(t.find('_') + 1));
      }
      types.emplace(key, std::move(builder).finish(key));
    } catch (const std::exception &e) {
      reject("resolving " + key + ": " + e.what());
    }
    building.erase(key);
    return key;
  }
};
} // namespace

void resolveTypes(Program &program, const Records &declarations) {
  Resolve resolve{program, declarations, {}};
  for (auto &[name, _] : declarations)
    resolve.need(name);
}

void elaborateTypes(Program &program, const Tree &tree, const Boundary &b,
                    const Value &tile) {
  // Record resolution already supports forward declarations. Evaluate the
  // independent source scopes concurrently and unify their exports once.
  Records declarations, arithmetic, boom;
  auto units = std::async(std::launch::async,
                          [&] { arithmeticTypes(arithmetic, tree, b, tile); });
  auto core = std::async(std::launch::async, [&] {
    if (tile.type != "RocketTileParams")
      boomTypes(boom, tree, b, tile);
  });
  interfaceTypes(declarations, tree, b, tile);
  core.get();
  units.get();
  for (auto *group : {&arithmetic, &boom}) {
    declarations.merge(*group);
    for (auto &[name, fields] : *group)
      require(declarations.at(name) == fields,
              "conflicting Scala record " + name);
  }
  resolveTypes(program, declarations);
}
} // namespace native::upstream
