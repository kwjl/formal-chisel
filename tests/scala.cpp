// Source-level checks for the native Scala elaborator. No JVM, CIRCT or
// pre-elaborated circuit is involved in these parser and encoding checks.
#include "scala.h"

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
} // namespace

int main() {
  try {
    forwarding();
    ras();
    std::cout << "PASS: native Scala parameters, loop expansion, source edits "
                 "and diagnostics\n";
  } catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
  }
}
