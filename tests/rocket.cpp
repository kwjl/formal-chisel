// The linked native port is an oracle here. Replace the missing constructors
// by compiling their unmodified Rocket sources, then compare interface and
// body.
#include "generic.h"
#include <iostream>

namespace {
using native::Class;
using native::Program;
using native::program_detail::read;
using std::string;

void check(bool ok, const string &why) {
  if (!ok)
    throw std::runtime_error(why);
}

template <typename F> void reject(F f, const string &why) {
  try {
    f();
  } catch (const std::runtime_error &e) {
    check(string(e.what()).find(why) != string::npos,
          "unexpected diagnostic: " + string(e.what()));
    return;
  }
  throw std::runtime_error("expected rejection: " + why);
}

string edit(string s, const string &from, const string &to) {
  auto at = s.find(from);
  check(at != string::npos, "failed test mutation");
  return s.replace(at, from.size(), to);
}

void compare(const Program &oracle, const Class &result) {
  const auto &expected = oracle.classes.at(result.name);
  check(expected.ports == result.ports && expected.body == result.body &&
            expected.base == result.base,
        "mismatching generator " + result.name);
}

void test(const std::filesystem::path &root) {
  auto rocket = root / "rocket-chip/src/main";
  auto util = rocket / "scala/util";
  const string barrier = read(util / "package.scala");
  const string plus = read(util / "PlusArg.scala");
  const string resource = read(rocket / "resources/vsrc/plusarg_reader.v");
  const string core = read(root / "boom/src/main/scala/v4/exu/core.scala");
  const Program oracle("cold/boom");
  const Program program(
      "cold/boom", {"OptimizationBarrier_UInt", "OptimizationBarrier_EntryData",
                    "OptimizationBarrier_TLBEntryData",
                    "OptimizationBarrier_PTE", "plusarg_reader"});
  auto generated = native::compileBarriers(program, barrier);
  check(generated.size() == 4, "wrong specialization count");
  for (const auto &c : generated)
    compare(oracle, c);
  auto source = edit(barrier, "OptimizationBarrier_${in.typeName}",
                     "Identity_${in.typeName}");
  auto renamed = native::compileGenericModule(program, source,
                                              "OptimizationBarrier", "MicroOp");
  check(renamed.name == "Identity_MicroOp" &&
            renamed.ports.ends_with(program.bundles.at("MicroOp").encoded),
        "module specialization ignored chiselTypeOf or desiredName");
  reject(
      [&] {
        native::compileBarriers(program,
                                edit(barrier, "io.y := io.x", "io.y := io.y"));
      },
      "expected");
  reject([&] { native::compileBarriers(program, source); },
         "no longer matches");
  auto reader = native::compilePlusArg(program, plus, core, resource);
  compare(oracle, reader);
  auto changed = edit(core, "13, width=5", "17, width=6");
  auto wider = native::compilePlusArg(program, plus, changed, resource);
  check(wider.ports != reader.ports &&
            wider.body.at(0).find("DEFAULT=17") != string::npos,
        "ignored changed PlusArg parameters");
  auto defaults =
      native::compilePlusArg(program, plus, "PlusArg(\"sample\")", resource);
  check(
      defaults.body.at(0) ==
          "blackbox plusarg_reader(DEFAULT=0, FORMAT=\"sample=%d\", WIDTH=32)",
      "incorrect apply default parameters");
  reject([&] { native::compilePlusArg(program, plus, core, resource + " "); },
         "resource");
  reject(
      [&] {
        native::compilePlusArg(program, plus, "PlusArg(\"test\",width=0)",
                               resource);
      },
      "width");
  reject(
      [&] {
        native::compilePlusArg(program, plus,
                               "PlusArg(\"test\",width=5,width=4)", resource);
      },
      "duplicate");
}
} // namespace

int main(int argc, char **argv) {
  try {
    check(argc == 2, "usage: test-rocket <source-root>");
    test(argv[1]);
    std::cout << "PASS: polymorphic Rocket modules and parameterized PlusArg "
                 "BlackBox\n";
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
}
