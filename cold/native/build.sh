#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
out="$PWD/.tools/cold"
mkdir -p "$out"
work=$(mktemp -d "$out/.build.XXXXXXXX")
trap 'find "$work" -depth -delete' EXIT
# Bound concurrent compiler processes. Starting a compiler per translation
# unit can exhaust RAM while CIRCT and the driver are building alongside us.
jobs=${FC_NATIVE_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 8)}
if ! [[ "$jobs" =~ ^[1-9][0-9]*$ ]]; then echo "Invalid compiler job count: $jobs" >&2; exit 1; fi
if [[ -z ${FC_NATIVE_JOBS:-} && "$jobs" -gt 12 ]]; then jobs=12; fi
printf '%s\0' cold/native/*.cpp cold/meta/*.cpp | xargs -0 -P "$jobs" -n 1 \
  sh -c '"$1" -std=c++20 -O3 -DNDEBUG -Wall -Wextra -Werror -pthread -c "$3" -o "$2/${3##*/}.o"' \
    compile "${CXX:-c++}" "$work"
"${CXX:-c++}" -std=c++20 -pthread "$work"/*.o -o "$work/chisel"
mv "$work/chisel" "$out/chisel"
