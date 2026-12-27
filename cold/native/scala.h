#pragma once

#include <map>
#include <string>
#include <string_view>

namespace native {
// Elaborate one Scala Chisel class into an FCB1 module record. The caller
// supplies constructor arguments and integer members inherited from BoomModule.
// Throws std::runtime_error on unsupported syntax or invalid parameters.
std::string compileScala(std::string_view source, std::string_view moduleName,
                         const std::map<std::string, int> &params);
} // namespace native
