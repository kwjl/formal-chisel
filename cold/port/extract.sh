#!/usr/bin/env bash
# One-time source migration from the pinned Scala reference. The native
# build neither runs this tool nor reads its JSONL working file.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$PWD/build/native/migrate
mkdir -p "$work"
if [[ ! -f .tools/cold/java || ! -f .tools/cold/classpath ]]; then
  echo 'Migration needs the pinned reference classes. Run python3 cold/prepare.py.' >&2
  exit 1
fi
java=$(cat .tools/cold/java)
classpath=$(cat .tools/cold/classpath)
maven="$PWD/.tools/scala/cache/https/repo.maven.apache.org/maven2"
compiler=$(awk -v root="$maven" '{printf "%s/%s:",root,$2}' cold/maven.lock)
plugin=$(awk -v root="$maven" '$2 ~ /\/chisel-plugin_.*\.jar$/ {print root "/" $2}' cold/maven.lock)
classes=$(mktemp -d "$work/classes.XXXXXXXX")
# Preserve the reference configuration, Diplomacy boundary and annotation
# filter. End the entry point at the handoff to the source extractor.
sed -e '/DirectEvents\.write/ {
  s/DirectEvents\.write/Extract.write/
  q
}' cold/src/main/scala/Elaborate.scala > "$work/Elaborate.scala"
grep -q 'Extract.write' "$work/Elaborate.scala"
printf '    }\n  }\n}\n' >> "$work/Elaborate.scala"
"$java" -Xmx4g -cp "${compiler%:}" scala.tools.nsc.Main \
  -classpath "$classpath" "-Xplugin:$plugin" -Ymacro-annotations \
  -language:reflectiveCalls -language:experimental.macros -language:implicitConversions \
  -d "$classes" cold/port/Extract.scala "$work/Elaborate.scala"
"$java" -Xmx10g -cp "$classes:$classpath" cold.Elaborate "$work/source.jsonl" --direct
mv "$work/source.anno.json" "$work/source.types.json" "$work/source.names.json" build/native/
mv "$work/source.jsonl" build/native/source.jsonl
