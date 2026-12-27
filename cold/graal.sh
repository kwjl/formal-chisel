#!/usr/bin/env bash
# Print a pinned GraalVM CE JAVA_HOME for the cold-build experiment.
set -euo pipefail

version=21.0.2
root=$(cd "$(dirname "$0")/.." && pwd -P)
dest="$root/.tools/graal"

fail() {
    printf 'graal: %s\n' "$*" >&2
    exit 1
}

reuse() {
    local home=$1 output
    [[ -x "$home/bin/java" && -x "$home/bin/javac" && -x "$home/bin/native-image" ]] || return 1
    output=$("$home/bin/native-image" --version 2>/dev/null) || return 1
    [[ "$output" == "native-image $version "* && "$output" == *"GraalVM CE $version+"* ]] || return 1
    (cd "$home" && pwd -P)
}

case "$(uname -s)-$(uname -m)" in
    Darwin-arm64)
        platform=macos-aarch64
        suffix=/Contents/Home
        sha=515e3a93acc7e1938daba83eda4272e5495fd302d7cdd99ec7ebf408ed505ab7
        ;;
    Linux-x86_64)
        platform=linux-x64
        suffix=
        sha=b048069aaa3a99b84f5b957b162cc181a32a4330cbc35402766363c5be76ae48
        ;;
    *) fail "Supported platforms are macOS arm64 and Linux x86-64." ;;
esac

if [[ -n "${JAVA_HOME:-}" ]] && reuse "$JAVA_HOME"; then exit 0; fi
if reuse "$dest$suffix"; then exit 0; fi
candidate=$(command -v native-image || true)
if [[ -n "$candidate" ]] && reuse "$(dirname "$candidate")/.."; then exit 0; fi
[[ ! -e "$dest" && ! -L "$dest" ]] || fail "Unexpected install at $dest. Leaving it untouched."

mkdir -p "$root/.tools"
stage=$(mktemp -d "$root/.tools/.graal.XXXXXXXX")
trap 'find "$stage" -depth -delete' EXIT
base="https://github.com/graalvm/graalvm-ce-builds/releases/download/jdk-$version"
url="$base/graalvm-community-jdk-${version}_${platform}_bin.tar.gz"
file="$stage/graal.tar.gz"
printf 'Downloading %s\n' "$url" >&2
curl -fsSL --proto '=https' --retry 3 -o "$file" "$url"
if command -v sha256sum >/dev/null; then
    digest=$(sha256sum "$file")
else
    digest=$(shasum -a 256 "$file")
fi
[[ "${digest%% *}" == "$sha" ]] || fail "SHA-256 mismatch for $url"

mkdir "$stage/graal"
tar -xzf "$file" -C "$stage/graal" --strip-components=1
reuse "$stage/graal$suffix" >/dev/null || fail "Invalid GraalVM installation"
mv -n "$stage/graal" "$root/.tools/"
[[ ! -e "$stage/graal" ]] || fail "$dest appeared during installation. Leaving it untouched."
reuse "$dest$suffix"
