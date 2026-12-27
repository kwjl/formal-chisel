#!/usr/bin/env bash
# Install the matching CIRCT/MLIR/LLVM headers and shared libraries for native builds.
set -euo pipefail
cd "$(dirname "$0")/.."

version=1.166.1
dest=.tools/direct
case "$(uname -s)-$(uname -m)" in
    Darwin-arm64)
        platform=macos-arm64
        digest=2583aae320ffa75929862d6ff4065611848a214ea5393a40b1443ca32799da0c
        extension=dylib
        ;;
    Linux-x86_64)
        platform=linux-x64
        digest=77f9c4e77a8d2b1d4b1437bece7960684272487ca23186660f5fbc313348a7d0
        extension=so
        ;;
    *) echo "CIRCT SDK requires macOS arm64 or Linux x86-64" >&2; exit 1 ;;
esac

complete() {
    local dir=$1 lib
    [[ -f "$dir/include/circt/Firtool/Firtool.h" &&
       -f "$dir/include/mlir/IR/Builders.h" &&
       -f "$dir/include/llvm/Config/llvm-config.h" ]] || return 1
    for lib in CIRCTFirtool CIRCTFIRRTL MLIRIR MLIRPass LLVMSupport; do
        [[ -f "$dir/lib/lib$lib.$extension" ]] || return 1
    done
}

if [[ -e "$dest" || -L "$dest" ]]; then
    if complete "$dest" && [[ -f "$dest/.sdk-sha256" && "$(<"$dest/.sdk-sha256")" == "$digest" ]]; then
        exit 0
    fi
    echo "Incompatible or incomplete CIRCT SDK in $dest. Move it aside and retry." >&2
    exit 1
fi

mkdir -p .tools
stage=$(mktemp -d .tools/.circt-sdk.XXXXXXXX)
trap 'find "$stage" -depth -delete' EXIT
release="firtool-$version"
archive="$stage/circt-full-shared-$platform.tar.gz"
url="https://github.com/llvm/circt/releases/download/$release/${archive##*/}"
curl --fail --location --proto '=https' --retry 3 --output "$archive" "$url"
if command -v sha256sum >/dev/null; then
    actual=$(sha256sum "$archive")
else
    actual=$(shasum -a 256 "$archive")
fi
if [[ "${actual%% *}" != "$digest" ]]; then
    echo "SHA-256 mismatch for $url" >&2
    exit 1
fi

# Include versioned libraries and symlinks. Skip the release's CLI tools,
# static objects, language bindings and unrelated test files.
tar -tzf "$archive" | grep -E "^$release/lib/lib[^/]+\\.$extension(\\..*)?$" > "$stage/libs"
mkdir "$stage/direct"
tar -xzf "$archive" -C "$stage/direct" --strip-components=1 -T "$stage/libs" "$release/include"
complete "$stage/direct" || { echo "Incomplete CIRCT SDK archive" >&2; exit 1; }
printf '%s\n' "$digest" > "$stage/direct/.sdk-sha256"
mv -n "$stage/direct" .tools/
[[ ! -e "$stage/direct" ]] || { echo "Concurrent SDK install at $dest" >&2; exit 1; }
