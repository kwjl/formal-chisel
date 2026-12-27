#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
out="$PWD/.tools/cold"
mkdir -p "$out"
"${CXX:-c++}" -std=c++20 -O3 -DNDEBUG -Wall -Wextra -Werror -pthread \
  cold/native/main.cpp cold/native/scala.cpp -o "$out/chisel.tmp"
mv "$out/chisel.tmp" "$out/chisel"
