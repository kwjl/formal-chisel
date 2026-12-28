#pragma once

#include "../native/program.h"

namespace native::shuttle {
Program build(const std::filesystem::path &sources,
              const std::filesystem::path &dir, unsigned width,
              const std::filesystem::path &report);
} // namespace native::shuttle
