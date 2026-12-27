#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
out="$PWD/.tools/cold"
mkdir -p "$out"
work=$(mktemp -d "$out/.build.XXXXXXXX")
trap 'find "$work" -depth -delete' EXIT
pids=()
for src in cold/native/*.cpp cold/meta/*.cpp; do
  "${CXX:-c++}" -std=c++20 -O3 -DNDEBUG -Wall -Wextra -Werror -pthread -c "$src" -o "$work/$(basename "$src").o" &
  pids+=("$!")
done
status=0
for pid in "${pids[@]}"; do wait "$pid" || status=1; done
if [[ "$status" != 0 ]]; then exit 1; fi
"${CXX:-c++}" -std=c++20 -pthread "$work"/*.o -o "$work/chisel"
mv "$work/chisel" "$out/chisel"
