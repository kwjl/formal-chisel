#!/usr/bin/env bash
# Pin native Sail separately from its generated, theorem-prover-only RV64D model.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
prefix="$root/.tools/sail"
mkdir -p "$prefix" "$root/build/sail"
scratch=$(mktemp -d "$root/build/sail/setup.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT

if [[ $# -gt 0 && "$1" != --lean ]]; then
    echo "Usage: $0 [--lean [GeneratedCheck.lean [InputModule.lean ...]]]" >&2
    exit 2
fi
case "$(uname -s)-$(uname -m)" in
    Darwin-arm64)
        target=Mac-arm64
        model_sha=d4cb62003cac4e4b6771ea60477dc8d68ba0844e0afacb12ba1466bb9d801f3b
        lean_target=darwin_aarch64
        lean_sha=74309b8f2312f0e8608e0281fd47b08d213bcd53f3c2099fcd10ce3a1a46f0c8 ;;
    Linux-aarch64|Linux-arm64)
        target=Linux-aarch64
        model_sha=6a322a627bbcb2fb378544521eede90f8a652bc018c41528774196618c9d39d8
        lean_target=linux_aarch64
        lean_sha=379047c81367a9f058a0f36b3574073b4c10f0ca126dd023e985053630f00b77 ;;
    Linux-x86_64)
        target=Linux-x86_64
        model_sha=840cc6e51834ad9ef2906bb96f948aee6d5e18ddbe6d40fc30310c58b9d8893d
        lean_target=linux
        lean_sha=089f7e513ed3e9436d191f4986330c0b53809c86b5997f5eb7f25550c374fa48 ;;
    *) echo "No pinned Sail release for $(uname -sm)" >&2; exit 1 ;;
esac

install_archive() {
    local name=$1 url=$2 sha=$3 dir="$scratch/pkg"
    if [[ -e "$prefix/$name" ]]; then
        if [[ ! -f "$prefix/$name/.archive" ]]; then
            echo "Existing directory is not a managed Sail package: $prefix/$name" >&2
            exit 1
        fi
        if [[ $(cat "$prefix/$name/.archive") == "$sha" ]]; then return; fi
    fi
    curl -fsSL --retry 3 -o "$scratch/download" "$url"
    if command -v sha256sum >/dev/null; then
        (cd "$scratch" && echo "$sha  download" | sha256sum -c -)
    else
        (cd "$scratch" && echo "$sha  download" | shasum -a 256 -c -)
    fi
    mkdir "$dir"
    case "$url" in
        *.zst) zstd -dc "$scratch/download" | tar -xf - -C "$dir" --strip-components=1 ;;
        *) tar -xzf "$scratch/download" -C "$dir" --strip-components=1 ;;
    esac
    if [[ "$name" == rv64d ]]; then
        # Use the exact lean-sail revision from the model's lake-manifest.
        # This is the sole change to the downloaded package metadata.
        grep -q "$runtime" "$dir/lake-manifest.json"
        sed '/^git =/,$d' "$dir/lakefile.toml" > "$scratch/lakefile.toml"
        echo 'path = "../runtime"' >> "$scratch/lakefile.toml"
        mv "$scratch/lakefile.toml" "$dir/lakefile.toml"
        rm "$dir/lake-manifest.json"
    fi
    echo "$sha" > "$dir/.archive"
    if [[ -e "$prefix/$name" ]]; then
        mv "$prefix/$name" "$scratch/old-$name"
    fi
    mv "$dir" "$prefix/$name"
}

install_archive native "https://github.com/riscv/sail-riscv/releases/download/0.17.1/sail-riscv-$target.tar.gz" "$model_sha"
mkdir -p "$prefix/bin"
if [[ ! -L "$prefix/bin/sail_riscv_sim" ]]; then
    ln -s "../native/bin/sail_riscv_sim" "$prefix/bin/sail_riscv_sim"
fi
[[ "$(readlink "$prefix/bin/sail_riscv_sim")" == ../native/bin/sail_riscv_sim ]]
[[ $("$prefix/bin/sail_riscv_sim" --version) == 0.17.1 ]]
echo "Sail RISC-V 0.17.1 ready at $prefix/bin/sail_riscv_sim"
if [[ $# == 0 ]]; then exit 0; fi

runtime=079463134b9c50450b8393e1566a09fc492a34d9
model=51c635c460125ac87955d061fcd902ce03b8011f
install_archive lean "https://github.com/leanprover/lean4/releases/download/v4.29.0/lean-4.29.0-$lean_target.tar.zst" "$lean_sha"
install_archive runtime "https://codeload.github.com/rems-project/lean-sail/tar.gz/$runtime" \
    fc9354b5ee585005f4505b111985c1dbca47adc582d80be284716c12d462f87b
install_archive rv64d "https://codeload.github.com/opencompl/sail-riscv-lean/tar.gz/$model" \
    97f81853e921b0241ed5ccb495097a02ba5a0af53d7602d05289837bd53a75b2

export PATH="$prefix/lean/bin:$PATH"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
unset LEAN_PATH LEAN_SYSROOT
(
    cd "$prefix/rv64d"
    if [[ ! -f lake-manifest.json ]]; then lake update; fi
    lake build LeanRV64D
)
# Always recheck the local contract and proof in an empty module directory.
# Project Lean 4.19 objects and cached product certificates cannot enter here.
export LEAN_PATH="$scratch:$prefix/rv64d/.lake/build/lib/lean:$prefix/runtime/.lake/build/lib/lean"
check_lean() {
    lean --tstack=400000 -DwarningAsError=true --root="$(dirname "$1")" -o "$scratch/$2.olean" "$1"
}
check_lean "$root/formal/RVFI.lean" RVFI
check_lean "$root/cold/sail/Bridge.lean" Bridge
if [[ $# -ge 2 ]]; then
    # Check each generated module in its own import context. In particular
    # the per-tile ALU proof uses only Std, independent of Sail simp lemmas.
    check=$2
    shift 2
    for input in "$@"; do
        module=$(basename "$input" .lean)
        if [[ ! "$module" =~ ^[A-Za-z][A-Za-z0-9_]*$ || -e "$scratch/$module.olean" ]]; then
            echo "Invalid or duplicate Lean module $module" >&2
            exit 1
        fi
        check_lean "$input" "$module"
    done
    check_lean "$check" GeneratedCheck
fi
