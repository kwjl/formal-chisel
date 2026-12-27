#!/usr/bin/env bash
# Optional, project-local CIRCT and Lean binaries. Rust and Icarus are separate.
set -euo pipefail
cd "$(dirname "$0")/.."

circt_version=1.166.1
lean_version=4.19.0

fail() {
    printf 'bootstrap: %s\n' "$*" >&2
    exit 1
}

case "$(uname -s)-$(uname -m)" in
    Darwin-arm64)
        circt_platform=macos-arm64
        lean_platform=darwin_aarch64
        circt_sha=2ab231e6e3dfea189b18a198e065d112d05b8aec8f46b218ac050f00390e9928
        lean_sha=94d4246fd90a152a4819419498d3e45c941a31638a57a0a8e32561494ab6cea7
        ;;
    Linux-x86_64)
        circt_platform=linux-x64
        lean_platform=linux
        circt_sha=2dada066fceff9731bc2ae1d7e552fa6d448bb777a472b4ca8e38cda88ab75ae
        lean_sha=6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe
        ;;
    *) fail "Prebuilt tools are configured for macOS arm64 and Linux x86_64." ;;
esac

matches_version() {
    local binary=$1 version
    [[ -x "$binary" ]] || return 1
    version=$("$binary" --version 2>/dev/null) || return 1
    case "${binary##*/}" in
        firtool) [[ "$version" == *"CIRCT firtool-$circt_version" ]] ;;
        lean) [[ "$version" == "Lean (version $lean_version,"* ]] ;;
        *) return 1 ;;
    esac
}

mkdir -p .tools
stage=$(mktemp -d .tools/.bootstrap.XXXXXXXX)
trap 'find "$stage" -depth -delete' EXIT

install_tool() {
    local package=$1 name=$2 url=$3 expected=$4
    local dest=".tools/$package" src="$stage/$package" archive="$stage/${url##*/}"
    local candidate digest
    if [[ -e "$dest" || -L "$dest" ]]; then
        matches_version "$dest/bin/$name" || fail "Unexpected installation at $dest. Leaving it untouched."
        printf 'Using %s\n' "$dest/bin/$name"
        return
    fi

    candidate=$(command -v "$name" || true)
    # Running an elan proxy can trigger a global toolchain download.
    if [[ "$name" == lean && "$candidate" -ef "$(command -v elan || true)" ]]; then
        candidate=""
    fi
    if matches_version "$candidate"; then
        printf 'Using %s\n' "$candidate"
        return
    fi

    if [[ "$name" == lean ]]; then
        command -v zstd >/dev/null || fail "Install zstd to extract Lean."
    fi
    printf 'Downloading %s\n' "$url"
    curl --fail --location --proto '=https' --retry 3 --output "$archive" "$url"
    if command -v sha256sum >/dev/null; then
        digest=$(sha256sum "$archive")
    else
        digest=$(shasum -a 256 "$archive")
    fi
    [[ "${digest%% *}" == "$expected" ]] || fail "SHA-256 mismatch for $url"

    mkdir "$src"
    if [[ "$name" == lean ]]; then
        zstd -dc "$archive" | tar -xf - -C "$src" --strip-components=1
    else
        tar -xzf "$archive" -C "$src" --strip-components=1 \
            "firtool-$circt_version/bin/firtool" "firtool-$circt_version/bin/circt-verilog"
    fi
    matches_version "$src/bin/$name" || fail "Cannot run the expected version of $name."
    mv -n "$src" .tools/
    [[ ! -e "$src" ]] || fail "$dest appeared during installation. Leaving it untouched."
    printf 'Installed %s\n' "$dest/bin/$name"
}

install_tool circt firtool \
    "https://github.com/llvm/circt/releases/download/firtool-$circt_version/firrtl-bin-$circt_platform.tar.gz" "$circt_sha"
install_tool lean lean \
    "https://github.com/leanprover/lean4/releases/download/v$lean_version/lean-$lean_version-$lean_platform.tar.zst" "$lean_sha"
