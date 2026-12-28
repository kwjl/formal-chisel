#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
sdk="$PWD/.tools/direct"
out="$PWD/.tools/cold"
mkdir -p "$out"
args=(-std=c++20 -fno-rtti -DNDEBUG -O3 -I"$sdk/include" -L"$sdk/lib" -Wl,-rpath,"$sdk/lib")
if [[ $(uname -s) == Linux ]]; then
    args+=(-Wl,--disable-new-dtags -pthread)
elif [[ $(uname -s) == Darwin && ${FC_JEMALLOC:-auto} != 0 ]]; then
    # Lowering on macOS creates many short-lived allocations. Link only
    # this executable, so the JVM baseline and Lean use their own allocators.
    libdir=$(pkg-config --variable=libdir jemalloc 2>/dev/null || true)
    if [[ -n $libdir && -f $libdir/libjemalloc.dylib ]]; then
        args+=("-Wl,-needed_library,$libdir/libjemalloc.dylib")
    fi
fi
"${CXX:-c++}" "${args[@]}" cold/direct/main.cpp -o "$out/direct.tmp" \
    -lCIRCT{Firtool,FIRRTL,FIRRTLTransforms,HW,HWTransforms,Seq,Comb,OM,SV,Debug,Sim,Emit,Verif,VerifTransforms,LTL,ImportFIRFile,Support,Transforms,FIRRTLToHW} \
    -lMLIR{IR,Pass,Support,Transforms} -lLLVMSupport
mv "$out/direct.tmp" "$out/direct"
