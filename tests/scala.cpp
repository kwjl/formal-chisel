// Source-level checks for the native Scala elaborator. No JVM, CIRCT or
// pre-elaborated circuit is involved in these parser and encoding checks.
#include "scala.h"

#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>

namespace {
using native::compileScala;
using std::string;
using Params = std::map<string, int>;

void check(bool ok, const string &message) {
  if (!ok)
    throw std::runtime_error(message);
}

string load(const string &name) {
  std::ifstream file("cold/boom/" + name + ".scala");
  check(file.good(), "missing upstream source for " + name);
  std::ostringstream content;
  content << file.rdbuf();
  return content.str();
}

string edit(string source, const string &from, const string &to) {
  auto pos = source.find(from);
  check(pos != string::npos, "test mutation did not apply: " + from);
  return source.replace(pos, from.size(), to);
}

void reject(const string &source, const string &module, const Params &params,
            const string &why) {
  try {
    (void)compileScala(source, module, params);
  } catch (const std::runtime_error &error) {
    string message = error.what();
    check(message.starts_with("Chisel line ") &&
              message.find(why) != string::npos,
          "unexpected error for '" + why + "': " + message);
    return;
  }
  throw std::runtime_error("accepted invalid input: " + why);
}

// Count exact FCB1 primitive names to check elaboration of the two loops.
size_t primitives(const string &module, const string &name) {
  string token = string("\x08\0\0\0", 4) + char(name.size()) + name;
  size_t result = 0;
  for (auto pos = module.find(token); pos != string::npos;
       pos = module.find(token, pos + token.size()))
    ++result;
  return result;
}

void forwarding() {
  const string name = "ForwardingAgeLogic";
  const auto source = load(name);
  const Params large{{"n", 24}};
  for (int n : {2, 3, 8, 16, 24, 32}) {
    auto record = compileScala(source, name, {{"n", n}});
    check(primitives(record, "geq") == size_t(n), "wrong mask count");
    check(primitives(record, "bits") == size_t(2 * n),
          "wrong priority scan length");
    check(primitives(record, "cat") == size_t(n), "incorrect Vec packing");
  }
  auto baseline = compileScala(source, name, large);
  auto changed = edit(source, "i.U >= io.youngest", "i.U > io.youngest");
  auto mutated = compileScala(changed, name, large);
  check(primitives(mutated, "gt") == 24 && !primitives(mutated, "geq"),
        "ignored a change to the forwarding predicate");
  check(
      compileScala("// class " + name + " {}\n/* nested /* } */ */\n" + source,
                   name, large) == baseline,
      "comments changed the module");
  reject(source, name, {}, "missing parameter");
  reject(source, name, {{"n", 0}}, "unsupported UInt width");
  reject(source, name, {{"n", 24}, {"m", 8}}, "unexpected parameter");
  reject(source + source, name, large, "ambiguous class");
  reject(source + "/*", name, large, "unterminated block comment");
  reject(edit(source, "(i % n).U", "(i % 0).U"), name, large,
         "division by zero");
  reject(edit(source, "0 until (2*n)", "0 until (3*n)"), name, large,
         "bit index out of bounds");
  reject(edit(source, "i.U >= io.youngest", "io.youngest"), name, large,
         "expected a Bool");
}

void ras() {
  const string name = "BoomRAS";
  const Params large{{"nRasEntries", 32}, {"vaddrBitsExtended", 40}};
  auto source = load(name);
  auto record = compileScala(source, name, large);
  check(primitives(record, "eq") == 1 && primitives(record, "and") == 1,
        "missing RAS bypass logic");
  auto changed = edit(source, "io.write_idx ===", "io.write_idx =/=");
  auto mutated = compileScala(changed, name, large);
  check(primitives(mutated, "neq") == 1 && !primitives(mutated, "eq"),
        "ignored a change to the bypass condition");
  auto narrow = large;
  narrow["vaddrBitsExtended"] = 32;
  check(compileScala(source, name, narrow) != record,
        "ignored the address width");
  auto shallow = large;
  shallow["nRasEntries"] = 8;
  check(compileScala(source, name, shallow) != record, "ignored the RAS depth");
  reject(source, name, {{"nRasEntries", 32}},
         "unknown signal vaddrBitsExtended");
  reject(edit(source, "ras(io.read_idx)", "ras(32)"), name, large,
         "vector index out of bounds");
  reject(edit(source, "ras(io.write_idx) :=", "io.write_addr :="), name, large,
         "illegal assignment destination");
  reject(edit(source, "RegNext(io.write_addr)", "custom(io.write_addr)"), name,
         large, "unknown signal custom");
  reject(edit(source, "io.read_addr :=", "io.unknown :="), name, large,
         "unknown signal io.unknown");
}
void callbacks() {
  const string source = R"SCALA(
class Flags(width: Int)(implicit p: Parameters) extends Module {
  val lanes = (0 until width).map(_ * 2)
  val io = IO(new Bundle {
    val data = Input(UInt((2 * width).W))
    val parity = Output(Bool())
  })
  val parity = {
    def bit(x: UInt, i: Int): Bool = {
      if (i == 0) x(0)
      else x(i) && bit(x, i - 2)
    }
    lanes.reverse.map(i => bit(io.data, i)).reduce(_ ^ _)
  }
  io.parity := parity
})SCALA";
  for (int n : {1, 2, 3, 6}) {
    auto compiled = compileScala(source, "Flags", {{"width", n}});
    check(primitives(compiled, "bits") == size_t(n * (n + 1) / 2),
          "wrong recursion depth");
    check(primitives(compiled, "and") == size_t(n * (n - 1) / 2),
          "skipped recursive level");
    check(primitives(compiled, "xor") == size_t(n - 1), "wrong reduction size");
  }
  const Params args{{"width", 3}};
  reject(edit(source, "i - 2", "i"), "Flags", args,
         "recursion or expansion limit");
  reject(edit(source, "_ ^ _", "_ ^ _ ^ _"), "Flags", args,
         "unbound placeholder");
  reject(edit(source, "0 until width", "0 until 0"), "Flags", args,
         "empty reduction");
  reject(edit(source, "i: Int", "i: Bool"), "Flags", args, "expected a scalar");
  reject(edit(source, "_ * 2", "_ * 4"), "Flags", args,
         "bit index out of bounds");
  check(native::scalaTokens("/* discard */ n => n << 1 // trailer") ==
            std::vector<string>{"n", "=>", "n", "<<", "1"},
        "missing generator tokens");
}

void rocket(const std::filesystem::path &sources) {
  auto read = [&](const string &file) {
    auto path = sources / "rocket-chip/src/main/scala/rocket" / file;
    std::ifstream f(path);
    check(f.good(), "cannot open " + path.string());
    std::ostringstream contents;
    contents << f.rdbuf();
    return contents.str();
  };
  const string alu = read("AMOALU.scala");
  const string source = alu + "\n" + read("Consts.scala");
  const string module = "AMOALU";
  const Params large{{"operandBits", 64}};
  auto baseline = compileScala(source, module, large);
  for (unsigned levels = 1; levels <= 3; ++levels) {
    auto result =
        compileScala(source, module, {{"operandBits", 32 << (levels - 1)}});
    check(primitives(result, "lt") == levels * (levels + 1) / 2,
          "wrong recursive comparison count");
    check(primitives(result, "shl") == levels - 1, "incorrect carry partition");
    check(primitives(result, "cat") == ((4u << (levels - 1)) - 1),
          "byte-mask tree width mismatch");
  }
  auto changed = edit(source, "M_XA_MIN ^ M_XA_MINU", "M_XA_MIN | M_XA_MINU");
  check(compileScala(changed, module, large) != baseline,
        "ignored local calculation");
  changed = edit(source, "M_XA_MAX  = \"b01101\"", "M_XA_MAX  = \"b01100\"");
  check(compileScala(changed, module, large) != baseline,
        "ignored source constant");
  reject(alu, module, large, "unknown signal M_SZ");
  reject(edit(source, "widths.reverse", "widths.missing"), module, large,
         "unsupported signal conversion");
  reject(edit(source, "!io.mask(w/8-1)", "!io.mask(w/8+10)"), module, large,
         "bit index out of bounds");
  reject(edit(source, "isLessUnsigned(x, y, n/2)", "isLessUnsigned(x, y, n)"),
         module, large, "recursion or expansion limit");
  std::cout << "PASS: Rocket AMOALU from Scala source at 32, 64 and 128 bits\n";

  const string integer = read("ALU.scala") + "\n" + read("Consts.scala");
  Params features{
      {"xLen", 64}, {"useZbb", 1}, {"useZbs", 1}, {"usingConditionalZero", 0}};
  baseline = compileScala(integer, "RocketALU", features);
  changed = edit(integer, "io.in1 ^ in2_inv", "io.in1 & in2_inv");
  check(compileScala(changed, "RocketALU", features) != baseline,
        "ignored ALU operator change");
  for (auto flag : {"useZbb", "useZbs", "usingConditionalZero"}) {
    auto invalid = features;
    invalid.at(flag) = 2;
    reject(integer, "RocketALU", invalid, "boolean ALU feature flag");
    invalid.erase(flag);
    reject(integer, "RocketALU", invalid, "expected xLen");
  }
  features.at("xLen") = 48;
  reject(integer, "RocketALU", features, "expected xLen=32 or 64");
  std::cout << "PASS: Rocket integer ALU operators and feature diagnostics\n";
}
} // namespace

int main(int argc, char **argv) {
  try {
    forwarding();
    ras();
    callbacks();
    check(argc <= 2, "usage: test-scala [source-root]");
    if (argc == 2)
      rocket(argv[1]);
    std::cout << "PASS: native Scala parameters, loop expansion, source edits "
                 "and diagnostics\n";
  } catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
  }
}
