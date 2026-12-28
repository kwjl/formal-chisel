// Exercise source-driven Chisel layout elaboration independently of the tile
// hardware builders. No manifest, pre-elaborated IR or bundle inputs are used.
#include "bundle_eval.h"
#include <chrono>
#include <fstream>
#include <iostream>

using namespace native::upstream;
using namespace native::upstream::elab;

namespace {
struct Scratch {
  fs::path path =
      fs::temp_directory_path() /
      ("fc-layout-" +
       to_string(std::chrono::steady_clock::now().time_since_epoch().count()));
  Scratch() { require(fs::create_directory(path), "create scratch directory"); }
  ~Scratch() {
    std::error_code ec;
    fs::remove_all(path, ec);
  }
  fs::path write(const string &name, const string &text) {
    auto dest = path / name;
    require(bool(std::ofstream(dest) << text), "write " + name);
    return dest;
  }
};

template <class F> void rejectWith(F f, const string &text) {
  try {
    f();
  } catch (const std::exception &e) {
    require(string(e.what()).find(text) != string::npos, e.what());
    return;
  }
  reject("expected rejection: " + text);
}

void userDefined(Scratch &dir) {
  Source source(dir.write("Link.scala", R"(
    trait Base extends Bundle { val q = Bool() }
    trait Left extends Base { val ack = Input(Bool()) }
    trait Right extends Base { val tag = UInt(log2Ceil(depth).W) }
    class Link(val w: Int, val count: Int = 2) extends Left with Right {
      val lanes = Flipped(Vec(count, Decoupled(UInt((w + 1).W))))
      val valid = Some(Bool())
      val parity = (w > 8).option(UInt((w - 1).W))
      val absent = Option.when(false)(unsupported())
      val out = if (w > 4) Output(SInt(width = w.W)) else null
    }
    class Wrapper extends Bundle {
      val left = new Link(8)
      val right = new Link(count = 1, w = 12)
      val same = new Link(8, 2)
      val gen = widths.map(w => UInt(w.n.W))
    }
    class Parent(width: Int, enabled: Boolean = true) extends Bundle {
      val inherited = if (enabled) UInt(width.W) else null
    }
    class Child(width: Int) extends Parent(width = width + 2) {
      val payload = Decoupled(UInt(width.W))
    }
    class Directions extends Bundle {
      val sink = Input(Vec(2, new Child(6)))
      val source = Output(new Child(6))
      val normal = new Child(6)
      val reverse = Flipped(new Child(6))
      val in = Input(Decoupled(UInt(8.W)))
    }
    class Raw extends Bundle {
      val child = Input(new Bundle {
        val data = Input(UInt(8.W))
        val OK = Output(Bool())
      })
      val raw = (new DecoupledIO(gen.cloneType))
      val ports = MixedVec(widths.map(port => Vec(port.n, Bool())))
    }
    trait A extends B
    trait B extends A
    class Bad extends Bundle { val n = UInt((-1).W) }
    class Unsupported extends Bundle { val bad = mystery(42) }
    class Cycle(val x: Int) extends Bundle { val c = new Cycle(x) }
    class Start extends Bundle { val nested = new Cycle(1) }
  )"));
  auto scope = Code(source.root);
  Records r;
  Layout layout(r, {{"depth", 17}});
  layout.templates["Link"] = scope;
  layout.traits = {{"Base", scope}, {"Left", scope}, {"Right", scope}};
  layout.skip = {"gen"};
  auto wrapper = layout.members(scope, "Wrapper");
  require(wrapper ==
              vector<string>{"left: Link", "right: Link_2", "same: Link"},
          "Link template instantiation and interning");
  require(r.at("Link") == vector<string>{"q: U1", "flip ack: U1", "tag: U5",
                                         "flip lanes: Vec(2, DecoupledIO_U9)",
                                         "valid: U1", "out: S8"},
          "parent linearization, optional fields and Decoupled orientation");
  require(r.at("Link_2").at(3) == "flip lanes: Vec(1, DecoupledIO_U13)" &&
              r.at("Link_2").at(5) == "parity: U11",
          "named arguments and optional field");
  layout.templates["Child"] = scope;
  layout.traits["Parent"] = scope;
  layout.publish("Directions", layout.members(scope, "Directions"));
  require(r.at("Child") ==
              vector<string>{"inherited: U8", "payload: DecoupledIO_U6"},
          "a parent constructor receives its arguments in a separate scope");
  native::Program program;
  resolveTypes(program, r);
  auto &leaves = program.bundles.at("Directions").leaves;
  auto direction = [&](string path, bool flip) {
    require(std::find(leaves.begin(), leaves.end(), std::pair{path, flip}) !=
                leaves.end(),
            "unexpected direction of " + path);
  };
  direction(".sink[1].payload.ready", true);
  direction(".sink[1].payload.bits", true);
  direction(".source.payload.ready", false);
  direction(".source.payload.bits", false);
  direction(".normal.payload.ready", true);
  direction(".normal.payload.bits", false);
  direction(".reverse.payload.ready", false);
  direction(".reverse.payload.bits", true);
  direction(".in.ready", true);
  layout.aliases["gen"] = "U13";
  layout.anonymous = {"Nested", "Ports"};
  layout.sequences["widths"] = {{{"n", 2}}, {{"n", 5}}};
  auto raw = layout.members(scope, "Raw");
  require(raw == vector<string>{"flip child: Nested", "raw: DecoupledIO_U13",
                                "ports: Ports"} &&
              r.at("Nested") == vector<string>{"data: U8", "OK: U1"} &&
              r.at("Ports") == vector<string>{"1: Vec(5, U1)", "0: Vec(2, U1)"},
          "nested direction coercion and mixed collection");
  rejectWith([&] { layout.members(scope, "Bad"); },
             "Chisel width out of range");
  rejectWith([&] { layout.members(scope, "Unsupported"); },
             "unknown Chisel data");
  rejectWith([&] { layout.members(scope, "A", {{"A", scope}, {"B", scope}}); },
             "cyclic Chisel inheritance");
  layout.templates["Cycle"] = scope;
  rejectWith([&] { layout.members(scope, "Start"); }, "recursive record");
}

bool has(const Records &r, const string &name, const string &field) {
  auto &f = r.at(name);
  return std::find(f.begin(), f.end(), field) != f.end();
}

void upstream(Scratch &dir, const fs::path &sources) {
  auto cfg = meta::evaluate(sources, "new WithNLargeBooms(64)");
  auto tile = cfg.tiles.front().at("tileParams");
  Boundary b;
  b.addressBits = 32;
  Tree t(sources);
  Records orig;
  boomTypes(orig, t, b, tile);
  require(has(orig, "MicroOp", "rob_idx: U7") &&
              has(orig, "Wakeup", "uop: MicroOp") &&
              has(orig, "FuncUnitReq_2", "rs3_data: U65") &&
              has(orig, "ExeUnitResp_2", "data: U64"),
          "parameterized BOOM requests and inherited fields");
  tile.fields.at("core").fields.at("numRobEntries") = Value::integer(192);
  tile.fields.at("icache").fields.at("dataECC") = Value::string("parity");
  b.addressBits = 36;
  Records changed;
  boomTypes(changed, t, b, tile);
  require(has(changed, "MicroOp", "rob_idx: U8") &&
              has(changed, "ICacheErrors", "correctable: Valid_U36") &&
              !has(changed, "ICacheErrors", "uncorrectable: Valid_U36"),
          "CDE and negotiated address width specialization");
  auto originalPath = t.boom;
  t.boom = dir.path / "v4";
  fs::copy(originalPath, t.boom, fs::copy_options::recursive);
  auto micro = readSource(t.boom / "common/micro-op.scala");
  auto spot = micro.find("val uop = new MicroOp()");
  require(spot != string::npos, "missing mixin member");
  micro.insert(
      spot,
      "val extraTag = Flipped(Vec(coreWidth, UInt((maxPregSz+1).W)))\n  ");
  dir.write("v4/common/micro-op.scala", micro);
  Records edited;
  boomTypes(edited, t, b, tile);
  for (auto &name : {"Wakeup", "BrResolutionInfo", "LDQEntry", "STQEntry",
                     "ExeUnitResp", "FuncUnitReq"})
    require(edited.at(name).front() == "flip extraTag: Vec(3, U8)",
            "mixin edit in " + string(name));
  require(changed.at("MicroOp") == edited.at("MicroOp"),
          "edit leaked outside inherited class");
}
} // namespace

int main(int argc, char **argv) {
  try {
    require(argc == 2, "expected upstream sources directory");
    Scratch tmp;
    userDefined(tmp);
    upstream(tmp, argv[1]);
    std::cout << "PASS: Scala bundle inheritance, argument binding, optional "
                 "fields and BOOM layout edits\n";
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
}
