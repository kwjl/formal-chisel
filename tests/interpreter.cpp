#include "../cold/meta/interpreter.h"
#include "../cold/meta/generator.h"
#include "../cold/meta/units.h"
#include <algorithm>
#include <chrono>
#include <fstream>
#include <iostream>

using namespace native;
using namespace native::upstream;

namespace {
struct TemporarySources {
  fs::path directory =
      fs::temp_directory_path() /
      ("chisel-interpreter-" +
       std::to_string(
           std::chrono::steady_clock::now().time_since_epoch().count()));
  TemporarySources() {
    require(fs::create_directory(directory), "temporary source directory");
  }
  ~TemporarySources() {
    std::error_code ec;
    fs::remove_all(directory, ec);
  }
  fs::path write(const string &name, const string &source) {
    auto path = directory / name;
    require(bool(std::ofstream(path) << source), "writing test source");
    return path;
  }
};
bool contains(const Program &p, const string &cls, const string &snippet) {
  auto &body = p.classes.at(cls).body;
  return std::any_of(body.begin(), body.end(), [&](const string &s) {
    return s.find(snippet) != string::npos;
  });
}
template <typename F> void rejects(F f, const string &expected) {
  try {
    f();
  } catch (const std::exception &e) {
    require(string(e.what()).find(expected) != string::npos, e.what());
    return;
  }
  throw std::runtime_error("unexpected success: " + expected);
}
void arraysAndRawModules(TemporarySources &src) {
  auto test = src.write("ArrayPorts.scala", R"(
    class Choose extends RawModule {
      val lanes = IO(Input(MixedVec(Seq(UInt(3.W), UInt(7.W)))))
      val result = IO(Output(UInt(7.W)))
      val slots = Array.fill(2)(0)
      val alias = slots
      alias(0) = 1
      val snapshot = slots.toArray
      slots(0) = 0
      require(snapshot(0) == 1)
      require(slots(0) == 0)
      val widths = Array(3, 7)
      widths(0) = widths(1)
      require(widths(0) == 7)
      result := lanes(snapshot(0))
    }
    class Outer extends Module {
      val data = IO(Input(UInt(7.W)))
      val result = IO(Output(UInt(7.W)))
      val child = Module(new Choose)
      child.lanes(0) := 0.U
      child.lanes(1) := data
      result := child.result
    }
  )");
  auto p = interpret({test}, "Outer");
  require(contains(p, "Choose", "result := lanes.1") &&
              contains(p, "Outer", "child.lanes.1 := data") &&
              !contains(p, "Outer", "child.clock") &&
              !contains(p, "Outer", "child.reset"),
          "mutable arrays, MixedVec ordering and unclocked child ports");
  auto raw = src.write("Clocked.scala", R"(
    class Clocked extends RawModule {
      val clock = IO(Input(Clock()))
      val in = IO(Input(MixedVec(Seq(Decoupled(UInt(3.W))))))
      val out = IO(Output(UInt(3.W)))
      val state = withClock(clock) { RegNext(in(0).bits) }
      out := state
    }
  )");
  auto clocked = interpret({raw}, "Clocked");
  require(contains(clocked, "Clocked", ", clock)") &&
              contains(clocked, "Clocked", "in.0.bits"),
          "explicit raw module clock and passive MixedVec");
  auto linked = src.write("LinkedRaw.scala", R"(
    class LinkedRaw extends Module {
      val result = IO(Output(UInt(3.W)))
      val child = Module(new ExplicitClock)
      child.clock := clock
      child.in(0).bits := 0.U
      child.in(0).valid := true.B
      child.in(0).ready := true.B
      result := child.out
    }
  )");
  buildInterpreted(clocked, {linked}, "LinkedRaw", {},
                   {{"ExplicitClock", "Clocked"}});
  require(contains(clocked, "LinkedRaw", "child.in.0.bits") &&
              !contains(clocked, "LinkedRaw", "child.reset"),
          "linked MixedVec with explicit clock");
  auto unclocked = src.write("Unclocked.scala", R"(
    class Unclocked extends RawModule {
      val y = IO(Output(Bool()))
      y := RegNext(false.B)
    }
  )");
  rejects([&] { interpret({unclocked}, "Unclocked"); },
          "requires an active clock");
  auto wide = src.write("Wide.scala", R"(
    class Wide extends Module {
      val data = IO(Input(UInt(8.W)))
      val sel = IO(Input(UInt(2.W)))
      val result = IO(Output(UInt(8.W)))
      val selected = Mux1H(sel, Seq(0.U(1.W), data))
      val observed = data & 1.U
      dontTouch(observed)
      result := selected
    }
  )");
  Program mux;
  LinkContext ctx;
  ctx.sourceNames = true;
  buildLinked(mux, wide, "Wide", {}, ctx);
  require(
      contains(mux, "Wide", "Wire(U8)") &&
          mux.directives.at("Wide").preserve == vector<string>{"observed"},
      "Mux1H should retain the widest input and dontTouch the resolved name");
  auto invalid = src.write("Bounds.scala", R"(
    class Bounds extends Module {
      val slots = Array.fill(2)(0)
      slots(2) = 1
    }
  )");
  rejects([&] { interpret({invalid}, "Bounds"); }, "Array index out of range");
}
void custom(TemporarySources &src) {
  auto infer = src.write("Infer.scala", R"(
    class Tagged(k: Int) extends Bundle {
      val x = UInt(8.W)
      def result = x + k.U
    }
    class Infer extends Module {
      val a = IO(Input(new Tagged(1)))
      val b = IO(Input(new Tagged(2)))
      val y = IO(Output(UInt(8.W)))
      val r = RegInit(0.U)
      val fixed = RegInit(0.U(1.W))
      val flag = RegInit(false.B)
      dontTouch(a)
      r := dontTouch(a.result)
      y := r + b.result
    }
  )");
  auto inferred = interpret({infer}, "Infer");
  auto &kept = inferred.directives.at("Infer").preserve;
  require(kept.size() == 2 && kept.front() == "a.x" && !kept.back().empty(),
          "dontTouch preserves bundle leaves and returns its argument");
  require(contains(inferred, "Infer", "RegInit(U, ") &&
              contains(inferred, "Infer", "fixed = RegInit(U1, ") &&
              contains(inferred, "Infer", "flag = RegInit(U1, "),
          "inferred and explicit register widths");
  require(contains(inferred, "Infer", "add(a.x, 1.U") &&
              contains(inferred, "Infer", "add(b.x, 2.U"),
          "per-instance bundle method captures");
  auto helper = src.write("Utils.scala", R"(
    trait LaneOps {
      def rotate(x: UInt, w: Int) = Cat(x(w-2,0), x(w-1))
    }
    object Functional {
      def transform(xs: Seq[UInt])(f: UInt => UInt) = xs.map(f)
    }
    class Lane(w: Int = 8) extends Module with LaneOps {
      require(w > 1)
      val io = IO(new Bundle {
        val in = Input(UInt(w.W))
        val out = Output(UInt(w.W))
      })
      io.out := rotate(io.in, w)
    }
  )");
  auto top = src.write("CrossFile.scala", R"(
    class FoldedFabric(n: Int, w: Int = 8) extends Module {
      require(n > 0)
      val io = IO(new Bundle {
        val in = Input(Vec(n, UInt(w.W)))
        val out = Output(UInt(w.W))
      })
      val lanes = Seq.tabulate(n) { i =>
        val m = Module(new Lane(w = w))
        m.io.in := io.in(i)
        m.io.out
      }
      val values = Functional.transform(lanes)(x => x ^ 3.U)
      io.out := values.reduce(_ ^ _)
    }
  )");
  auto p = interpret({top, helper}, "FoldedFabric", {{"n", 3}});
  require(p.classes.size() == 2 &&
              contains(p, "FoldedFabric", "m_2.io.in := io.in[2]") &&
              contains(p, "FoldedFabric", "xor(m.io.out, 3.U") &&
              contains(p, "Lane", "bits(io.in, 6, 0)"),
          "multi-file elaboration");
  auto q = interpret({helper, top}, "FoldedFabric", {{"n", 4}, {"w", 11}});
  require(contains(q, "Lane", "bits(io.in, 9, 0)") &&
              contains(q, "FoldedFabric", "m_3.io.out"),
          "constructor parameters");
  rejects([&] { interpret({top, helper}, "FoldedFabric", {{"n", 0}}); },
          "failed Scala requirement");
  rejects([&] { interpret({top}, "FoldedFabric", {{"n", 2}}); },
          "unknown module Lane");
  auto ranges = src.write("Descending.scala", R"(
    class Descending extends Module {
      require((3 to 0 by -1).size == 4)
      require((3 to 3 by -1).size == 1)
      require((3 until 0 by -1).size == 3)
      require((0 to 3 by -1).size == 0)
      val y = IO(Output(UInt(8.W)))
      val indices = (5 to 1 by -2)
      y := indices(2).U
    }
  )");
  require(
      contains(interpret({ranges}, "Descending", {}), "Descending", "y := 1.U"),
      "inclusive descending range");
  auto scoped = src.write("Scoped.scala", R"(
    class Scoped extends Module {
      val enabled = true
      val n = enabled match {
        case true => 1
        case _ => 2
      }
      require(n == 1)
      val rst = IO(Input(Bool()))
      val other = IO(Input(Clock()))
      val x = IO(Input(Bool()))
      withClock(other) {
        withReset(rst) {
          assert(x)
          printf("active")
        }
      }
    }
  )");
  auto domains = interpret({scoped}, "Scoped", {});
  require(contains(domains, "Scoped", "asUInt(rst)") &&
              contains(domains, "Scoped", "assert(other, x,") &&
              contains(domains, "Scoped", "printf(other,"),
          "scoped assertion and printf");
  auto m = src.write("Client.scala", R"(
    class Client extends Module {
      val io = IO(new Bundle {
        val input = Input(UInt(8.W))
        val output = Output(UInt(8.W))
      })
      val node = Module(new Preexisting())
      node.io.in := io.input
      io.output := node.io.out
    }
  )");
  buildInterpreted(p, {m}, "Client", {}, {{"Preexisting", "Lane"}});
  require(contains(p, "Client", "node = Module(Lane)") &&
              contains(p, "Client", "io.output := node.io.out"),
          "typed child linkage");
}
void parameters(TemporarySources &src) {
  auto file = src.write("Params.scala", R"(
    case class Tap(width: Int, bit: Int = 0) {
      require(bit >= 0 && bit < width)
    }
    trait SharedFilter {
      def combine(a: Bool, b: Bool) = a || b
    }
    trait ModifiedFilter extends SharedFilter {
      override def combine(a: Bool, b: Bool) = !super.combine(a, b)
    }
    class Sampling(w: Int)(implicit p: Parameters) extends Module with ModifiedFilter {
      val width = w + p(ExtraBits)
      val left = Tap(width)
      val right = left.copy(bit = width - 1)
      val in = IO(Input(UInt(width.W)))
      val out = IO(Output(Bool()))
      val selected = IO(Output(UInt(2.W)))
      lazy val sampled = RegNext(in)
      out := combine(sampled(left.bit), sampled(right.bit))
      selected := PriorityEncoder(in(3,0))
    }
  )");
  auto p = interpret({file}, "Sampling", {{"w", 5}, {"ExtraBits", 3}});
  auto image = src.directory / "Sampling.bin";
  compileModuleGenerator({file}, "Sampling", image);
  auto replay = runModuleGenerator(image, {{"w", 5}, {"ExtraBits", 3}});
  require(p.classes.at("Sampling").body == replay.classes.at("Sampling").body,
          "implicit and inherited bindings survive compilation");
  const auto &body = p.classes.at("Sampling").body;
  require(std::count_if(body.begin(), body.end(),
                        [](const string &s) {
                          return s.find("Reg(U8, clock)") != string::npos;
                        }) == 1,
          "lazy register should be shared");
  require(contains(p, "Sampling", ", 7, 7)") &&
              contains(p, "Sampling", "or(") && contains(p, "Sampling", "eq("),
          "case class copying, implicit argument and super dispatch");
  require(contains(p, "Sampling", ", 2.U(2.W), 3.U(2.W))"),
          "empty priority selector uses the last index");
  rejects([&] { interpret({file}, "Sampling", {{"w", 5}}); },
          "unknown Scala identifier ExtraBits");
  auto optional = src.write("Optional.scala", R"(
    class Optional(enabled: Boolean) extends Module {
      val io = IO(new Bundle {
        val a = Option.when(enabled)(Input(UInt(8.W)))
        val out = Output(UInt(8.W))
      })
      io.out := io.a.map(x => x + 1.U).getOrElse(0.U)
    }
  )");
  auto enabled = interpret({optional}, "Optional", {{"enabled", 1}});
  auto disabled = interpret({optional}, "Optional", {{"enabled", 0}});
  require(enabled.classes.at("Optional").ports !=
                  disabled.classes.at("Optional").ports &&
              contains(enabled, "Optional", "add(io.a") &&
              contains(disabled, "Optional", "io.out := 0.U"),
          "optional IO follows Scala configuration");
  rejects([&] { interpret({optional}, "Optional", {{"enabled", 2}}); },
          "expected Scala Boolean");
  auto recursive = src.write("Recursive.scala", R"(
    class Recursive extends Module {
      val child = Module(new Recursive())
    }
  )");
  rejects([&] { interpret({recursive}, "Recursive"); },
          "recursive instantiation");
  auto invalid = src.write("Invalid.scala", R"(
    class Invalid extends Module {
      val lane = Module(new Sampling(unknown = 3))
    }
  )");
  rejects([&] { interpret({file, invalid}, "Invalid"); },
          "missing constructor or method argument w");
  auto badCall = src.write("Unsafe.scala", R"(
    class Unsafe extends Module {
      val inputs = Seq.fill(65536,65536)(true.B)
    }
  )");
  rejects([&] { interpret({badCall}, "Unsafe"); }, "excessive collection size");
}
void linkedGenerators(const Tree &tree, TemporarySources &src) {
  auto file = tree.rocket / "rocket/Breakpoint.scala";
  auto generate = [](const fs::path &file, int count, int context) {
    Program p;
    record(p, "MStatus", {"debug: U1", "prv: U2"});
    LinkContext links;
    links.types["MStatus"] = {"MStatus", {}};
    links.sourceNames = true;
    buildLinked(p, file, "BreakpointUnit",
                {{"n", count},
                 {"xLen", 64},
                 {"vaddrBits", 39},
                 {"coreParams.useBPWatch", 1},
                 {"coreParams.mcontextWidth", context},
                 {"coreParams.scontextWidth", context}},
                links);
    return p;
  };
  auto disabled = generate(file, 0, 0);
  auto enabled = generate(file, 2, 0);
  const string bp = "BreakpointUnit";
  require(disabled.classes.at(bp).body.size() == 6 &&
              contains(enabled, bp, "val en_1 = and(") &&
              contains(enabled, bp,
                       "cat(io.bp[1].control.s, io.bp[1].control.u)") &&
              contains(enabled, bp, "val _io_xcpt_ld_T_1 = eq(") &&
              contains(enabled, bp, "io.bpwatch[1].rvalid[0] := 1.U"),
          "active and inactive Rocket breakpoints");
  auto extra = generate(file, 1, 7);
  require(contains(extra, bp, "bits(io.mcontext, 6, 0)") &&
              contains(extra, bp, "bits(io.scontext, 6, 0)") &&
              !contains(enabled, bp, "bits(io.mcontext"),
          "context-dependent Bundle methods");
  auto source = readSource(file);
  auto pos = source.find("def maskMax = 4");
  require(pos != string::npos, "breakpoint mask mutation site");
  source.replace(pos, 15, "def maskMax = 5");
  auto changed = generate(src.write("WiderMask.scala", source), 2, 0);
  require(!contains(enabled, bp, "bits(io.bp[1].address, 3, 3)") &&
              contains(changed, bp, "bits(io.bp[1].address, 3, 3)"),
          "scanLeft mask responds to changes in Scala method body");

  Program passthrough;
  record(passthrough, "HellaCacheIO", {"flip ready: U1", "valid: U1"});
  hellaArbiter(passthrough, tree, 1);
  require(passthrough.classes.at("HellaCacheArbiter").body ==
              vector<string>{"io.mem := io.requestor[0]"},
          "bulk connect between complementary port directions");

  auto names = src.write("Names.scala", R"(
    class Names extends Module {
      val in = IO(Input(new Packet))
      val out = IO(Output(Vec(3, Bool())))
      val prefix = in.bits.tail.scanLeft(in.bits.head)(_ || _)
      val alias = prefix
      for (i <- 0 until 3) { out(i) := !alias(i) }
      in.flag.foreach(x => out(0) := x)
    }
  )");
  for (bool flag : {false, true}) {
    Program p;
    vector<string> fields{"bits: Vec(3, U1)"};
    if (flag)
      fields.push_back("flag: U1");
    record(p, "Packet", fields);
    LinkContext links;
    links.types["Packet"] = {"Packet", {}};
    links.optionalFields["Packet"] = {"flag"};
    links.sourceNames = true;
    buildLinked(p, names, "Names", {}, links);
    require(contains(p, "Names", "val prefix_2 = or(prefix_1, in.bits[2])") &&
                contains(p, "Names", "val _out_1_T = eq(prefix_1,") &&
                contains(p, "Names", "out[0] := in.flag") == flag,
            "Scala collection names, aliases and linked Option fields");
  }
}
void templateIsolation(TemporarySources &src) {
  auto file = src.write("Family.scala", R"(
    class Packet extends Bundle { val payload = UInt(8.W) }
    class Child extends Module { val flag = Reg(Bool()) }
    class Span(n: Int, ticks: Range) {
      def this(n: Int) = this(n, 0 until n)
      require(ticks.step == -1 && ticks.size == 3)
    }
    class Meter(ticks: Range) extends AffectsChiselPrefix {
      def this(n: Int) = { this(0 until n) }
      val count = RegInit(ticks.last.U)
      val child = Module(new Child)
    }
    class Family(n: Int) extends Module {
      val in = IO(Input(new Packet))
      val meter = new Meter(n)
      val span = new Span(n, 3 to 1 by -1)
      if (n == 1) {
        val mem = Mem(2, new Packet)
        mem(0) := in
      } else {
        val MPORT = Wire(new Packet)
        MPORT := in
      }
    }
  )");
  Program p;
  buildTemplates(p, file, "Family",
                 {{"Memory", {1}}, {"Copy", {1}}, {"Plain", {2}}});
  require(contains(p, "Memory", "MPORT := in") &&
              contains(p, "Plain", "MPORT.payload := in.payload") &&
              p.classes.at("Copy").body == p.classes.at("Memory").body,
          "memory ports must stay local to a module specialization");
  require(contains(p, "Child", "val flag = Reg(") &&
              contains(p, "Plain", "val meter_count = RegInit("),
          "constructor prefix must stay local to its owning module");
  Program reversed;
  buildTemplates(reversed, file, "Family", {{"Plain", {2}}, {"Memory", {1}}});
  for (auto key : {"Child", "Memory", "Plain"})
    require(p.classes.at(key).body == reversed.classes.at(key).body,
            "specialization order changed " + string(key));
}
void diplomacyBody(const Tree &tree, TemporarySources &src) {
  auto elaborate = [](const fs::path &file, int count) {
    Program p;
    p.classes["Switch"].name = "Switch";
    Module m(p, "Switch", "Switch", "auto", "U1", false);
    m.wire("a", vec(4));
    m.wire("b", vec(3));
    m.wire("c", vec(3));
    m.wire("d", vec(3));
    BoundNode links;
    links.in = {{"a", vec(4), {{"source.num", count}}},
                {"b", vec(3), {{"source.num", 1}}}};
    links.out = {{"c", vec(3), {}}, {"d", vec(3), {}}};
    interpretDiplomacyBody(m, file, "IntXbar", "Impl", {{"intnode", links}});
    return p;
  };
  auto file = tree.rocket / "interrupts/Xbar.scala";
  auto p = elaborate(file, 2);
  require(contains(p, "Switch", "c[1] := a[1]") &&
              contains(p, "Switch", "d[2] := b[0]"),
          "ordered negotiated edges and fan-out");
  rejects([&] { elaborate(file, 1); }, "Vec connect size mismatch");
  auto source = readSource(file);
  auto pos = source.find("i.take(e.source.num)");
  require(pos != string::npos, "crossbar mutation site");
  source.replace(pos, 6, "i.takeRight");
  auto edited = elaborate(src.write("EditedXbar.scala", source), 2);
  require(contains(edited, "Switch", "c[1] := a[3]") &&
              contains(edited, "Switch", "d[2] := b[2]"),
          "crossbar wiring follows the Scala implementation");
}
void reusableGenerator(TemporarySources &src) {
  auto helpers = src.write("Operators.scala", R"(
    trait Operators {
      def combine(xs: Seq[UInt])(f: (UInt, UInt) => UInt) = xs.reduce(f)
    }
  )");
  auto top = src.write("Reusable.scala", R"(
    class Reusable(n: Int, width: Int = 8) extends Module with Operators {
      require(n > 1)
      case class Shape(w: Int = width, count: Int = n)
      val shape = Shape().copy(w = width + tile.extra)
      val xs = IO(Input(Vec(shape.count, UInt(shape.w.W))))
      val y = IO(Output(UInt(shape.w.W)))
      y := combine(Seq.tabulate(shape.count) { i => xs(i) }) { (a, b) => a ^ b }
    }
  )");
  using Params = std::map<string, int>;
  Params small{{"n", 2}, {"tile.extra", 0}};
  Params large{{"n", 5}, {"width", 15}, {"tile.extra", 1}};
  auto a = interpret({top, helpers}, "Reusable", small);
  auto b = interpret({top, helpers}, "Reusable", large);
  auto path = src.directory / "Reusable.bin";
  compileModuleGenerator({top, helpers}, "Reusable", path);
  auto bytes = program_detail::read(path);
  compileModuleGenerator({helpers, top}, "Reusable", path);
  require(bytes == program_detail::read(path) &&
              bytes.find(src.directory.string()) == string::npos,
          "generator depends on input ordering or absolute path");
  fs::remove(top);
  fs::remove(helpers);
  require(
      moduleGeneratorSignature(path) ==
          R"({"top":"Reusable","parameters":[{"name":"n","type":"Int","required":true},{"name":"width","type":"Int","required":false,"default":"8"}]})",
      "compiled parameter names, types and unevaluated defaults");
  auto compare = [&](const Params &args, const Program &expected) {
    auto generated = runModuleGenerator(path, args);
    auto &got = generated.classes.at("Reusable");
    auto &ref = expected.classes.at("Reusable");
    require(got.ports == ref.ports && got.body == ref.body,
            "detached generator differs from fresh source elaboration");
  };
  require(a.classes.at("Reusable").ports != b.classes.at("Reusable").ports,
          "different specs should change the elaborated interface");
  compare(small, a);
  compare(large, b);
  compare(small, a);
  auto bad = small;
  bad["tile.exra"] = 1;
  rejects([&] { runModuleGenerator(path, bad); }, "tile.exra");
  bad = small;
  bad["widht"] = 7;
  rejects([&] { runModuleGenerator(path, bad); }, "widht");
  bad = small;
  bad["n"] = 1;
  rejects([&] { runModuleGenerator(path, bad); }, "failed Scala requirement");
  rejects([&] { runModuleGenerator(path, {}); }, "missing constructor");
  src.write("Reusable.bin", bytes + "x");
  rejects([&] { runModuleGenerator(path, small); }, "trailing data");
  src.write("Reusable.bin", bytes.substr(0, bytes.size() - 1));
  rejects([&] { runModuleGenerator(path, small); }, "truncated");
  src.write("Reusable.bin", "bad-magic");
  rejects([&] { runModuleGenerator(path, small); }, "incompatible");
  auto word = src.write("Word.scala", R"(
    class Word(words: Seq[Long], index: Int) extends Module {
      val y = IO(Output(UInt(32.W)))
      y := words(index).U(32.W)
    }
  )");
  compileModuleGenerator({word}, "Word", path);
  fs::remove(word);
  require(moduleGeneratorSignature(path).find("Seq[Long]") != string::npos,
          "generic constructor type in signature");
  auto rom =
      runModuleGenerator(path, {{"index", 1}}, {{"words", {0, 0xffffffffLL}}});
  require(contains(rom, "Word", "4294967295.U(32.W)"),
          "compiled Seq[Long] lost high word bit");
}

void examples(const Tree &tree, TemporarySources &src) {
  auto r = tree.rocket / "rocket", u = tree.rocket / "util";
  auto file = tree.boom / "ifu/bpd/ras.scala";
  auto boom = interpret({file}, "BoomRAS",
                        {{"nRasEntries", 16}, {"vaddrBitsExtended", 40}});
  require(contains(boom, "BoomRAS", "Reg("), "BOOM RAS");
  auto age = interpret({tree.boom / "lsu/lsu.scala"}, "ForwardingAgeLogic",
                       {{"n", 24}});
  require(contains(age, "ForwardingAgeLogic", "found_idx := 23.U"),
          "BOOM age logic");
  auto timer = interpret({u / "Timer.scala"}, "Timer",
                         {{"initCount", 62}, {"maxInflight", 8}});
  require(contains(timer, "Timer", "RegInit("), "Rocket timer");
  auto lcg = interpret({u / "LCG.scala"}, "LCG", {{"w", 37}});
  require(lcg.classes.contains("LCG16"), "LCG child module");
  auto alu =
      interpret({r / "AMOALU.scala", r / "Consts.scala", r / "package.scala"},
                "AMOALU", {{"operandBits", 64}});
  require(contains(alu, "AMOALU", "add("), "Rocket AMOALU");
  std::map<string, int> params = {
      {"xLen", 64},
      {"fLen", 64},
      {"usingCompressed", 1},
      {"coreInstBits", 16},
      {"coreInstBytes", 2},
      {"decodeWidth", 1},
      {"fetchWidth", 2},
      {"fetchBytes", 4},
      {"retireWidth", 1},
      {"vaddrBitsExtended", 40},
      {"vaddrBits", 39},
      {"CacheBlockBytes", 64},
      {"tileParams.btb.get.nEntries", 28},
      {"tileParams.btb.get.nMatchBits", 14},
      {"tileParams.btb.get.nPages", 6},
      {"tileParams.btb.get.updatesOutOfOrder", 0},
      {"tileParams.btb.get.bhtParams.get.historyLength", 8},
      {"tileParams.btb.get.bhtParams.get.counterLength", 1},
      {"tileParams.icache.get.nSets", 64},
      {"tileParams.btb.get.nRAS", 6},
      {"tileParams.btb.get.bhtParams.get.nEntries", 512},
      {"tileParams.btb.get.bhtParams.get.historyBits", 3}};
  vector<fs::path> files = {r / "IBuf.scala",        r / "RVC.scala",
                            r / "Frontend.scala",    r / "BTB.scala",
                            u / "Replacement.scala", u / "ShiftQueue.scala"};
  auto ib = interpret(files, "IBuf", params);
  require(contains(ib, "IBuf", "Module(RVCExpander)") &&
              contains(ib, "RVCExpander", "io.out.bits :="),
          "IBuf with RVCExpander");
  auto btb = interpret(files, "BTB", params);
  require(contains(btb, "BTB", "Mem(512, U1)") &&
              contains(btb, "BTB", "Reg(Vec(28, U13)") &&
              contains(btb, "BTB", "mul(221.U"),
          "BTB + BHT + PLRU");
  params["tileParams.btb.get.nEntries"] = 16;
  auto small = interpret(files, "BTB", params);
  require(contains(small, "BTB", "Reg(Vec(16, U13)") &&
              small.classes.at("BTB").body != btb.classes.at("BTB").body,
          "BTB customization");
  auto queue = interpret({u / "ShiftQueue.scala"}, "ShiftQueue",
                         {{"gen", 32}, {"entries", 5}, {"flow", 1}});
  require(contains(queue, "ShiftQueue", "Reg(Vec(5, U32)") &&
              contains(queue, "ShiftQueue", "io.mask :="),
          "ShiftQueue");
  auto source = readSource(r / "BTB.scala");
  auto pos = source.find("math.sqrt(3)");
  require(pos != string::npos, "BHT mutation site");
  source.replace(pos, 12, "math.sqrt(2)");
  files[3] = src.write("Altered.scala", source);
  auto edited = interpret(files, "BTB", params);
  require(contains(edited, "BTB", "mul(181.U") &&
              edited.classes.at("BTB").body != small.classes.at("BTB").body,
          "changed upstream math");
  source.replace(pos, 12, "unknown(123)");
  src.write("Altered.scala", source);
  rejects([&] { interpret(files, "BTB", params); },
          "unknown Scala or Chisel function unknown");
}
} // namespace
int main(int argc, char **argv) {
  try {
    require(argc == 2, "expected Rocket + BOOM source root");
    TemporarySources files;
    custom(files);
    arraysAndRawModules(files);
    parameters(files);
    reusableGenerator(files);
    linkedGenerators(Tree(argv[1]), files);
    templateIsolation(files);
    diplomacyBody(Tree(argv[1]), files);
    examples(Tree(argv[1]), files);
    std::cout << "Native Scala source-set, higher-order, child and mutation "
                 "tests passed\n";
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
}
