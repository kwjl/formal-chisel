#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
out="$PWD/.tools/cold"
sources=(cold/native/*.cpp cold/meta/*.cpp)
if [[ ${1:-} == --with-shuttle ]]; then
    port=$(PYTHONPATH=cold/chipyard python3 -c 'import shuttle; print(shuttle.ports())')
    out="$PWD/.tools/private/shuttle"
    sources+=("$port/shuttle.cpp")
    export FC_SHUTTLE_INCLUDE="$port"
else
    unset FC_SHUTTLE_INCLUDE
fi
mkdir -p "$out"
work=$(mktemp -d "$out/.build.XXXXXXXX")
trap 'find "$work" -depth -delete' EXIT
# Bound concurrent compiler processes. Starting a compiler per translation
# unit can exhaust RAM while CIRCT and the driver are building alongside us.
jobs=${FC_NATIVE_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 8)}
if ! [[ "$jobs" =~ ^[1-9][0-9]*$ ]]; then echo "Invalid compiler job count: $jobs" >&2; exit 1; fi
if [[ -z ${FC_NATIVE_JOBS:-} && "$jobs" -gt 12 ]]; then jobs=12; fi
printf '%s\0' "${sources[@]}" | xargs -0 -P "$jobs" -n 1 \
  sh -c 'if [ -n "${FC_SHUTTLE_INCLUDE:-}" ]; then
      set -- "$1" "$2" "$3" -DFC_PRIVATE_SHUTTLE -I"$FC_SHUTTLE_INCLUDE" -Icold/meta
    fi
    compiler=$1; out=$2; src=$3; shift 3
    "$compiler" "$@" -std=c++20 -O3 -DNDEBUG -Wall -Wextra -Werror -pthread -c "$src" -o "$out/${src##*/}.o"' \
    compile "${CXX:-c++}" "$work"
link=(-std=c++20 -pthread)
# Parallel CDE and Scala elaboration creates many short-lived syntax trees.
# Use the same optional Darwin allocator and opt-out as the CIRCT tools.
if [[ $(uname -s) == Darwin && ${FC_JEMALLOC:-auto} != 0 ]]; then
    libdir=$(pkg-config --variable=libdir jemalloc 2>/dev/null || true)
    if [[ -n $libdir && -f $libdir/libjemalloc.dylib ]]; then
        link+=("-Wl,-needed_library,$libdir/libjemalloc.dylib")
    fi
fi
"${CXX:-c++}" "${link[@]}" "$work"/*.o -o "$work/chisel"
mv "$work/chisel" "$out/chisel"
