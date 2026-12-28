#pragma once

#include "../cold/native/program.h"

namespace native {
// The port used a scalar DecoupledIO as a shorthand for three assignments
// even when bits carried a whole aggregate. Derive their order and direction
// from the reference type, independently of the generator under test.
inline std::vector<std::string> referenceBody(const Program &reference,
                                              const Class &module) {
  using namespace program_detail;
  std::vector<string> body;
  for (const auto &line : module.body) {
    if (!line.starts_with("connect(DecoupledIO_U5,")) {
      body.push_back(line);
      continue;
    }
    auto [type, args] = split(inside(line, "connect(", ')'), ",");
    auto [dst, src] = split(args, ",");
    for (const auto &[path, flip] : reference.bundles.at(string(type)).leaves)
      body.push_back(string(flip ? src : dst) + path +
                     " := " + string(flip ? dst : src) + path);
  }
  return body;
}
} // namespace native
