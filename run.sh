#!/usr/bin/env bash
set -euo pipefail
: "${AFTERGLOW_REPO:?Path to a local Afterglow git repository}"
: "${TOLGLOW_REPO:?Path to a local Tolglow git repository}"
here=$(cd "$(dirname "$0")" && pwd)
result=${1:-"$PWD"}
mkdir -p "$result"
result=$(cd "$result" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir "$tmp/archived" "$tmp/afterglow" "$tmp/tolglow"
git -C "$AFTERGLOW_REPO" archive 48b9c034216fe75693fddf31f31f06547d21c3b5 src test resources | tar -xf - -C "$tmp/archived"
git -C "$AFTERGLOW_REPO" archive 0258712873bd04bc8aeced2a44b0ad29095fee27 src resources project.clj | tar -xf - -C "$tmp/afterglow"
git -C "$TOLGLOW_REPO" archive 6f8342973b28aa8f3b33e015154ccbd8be52eb8c | tar -xf - -C "$tmp/tolglow"
export AFTERGLOW_ROOT="$tmp/afterglow"
cd "$tmp/tolglow"
leincp=$(lein classpath)
java -Djava.awt.headless=true -cp "$tmp/archived/src:$tmp/archived/test:$tmp/archived/resources:$leincp" clojure.main "$here/archive.clj" "$result/archive.json"
java -Djava.awt.headless=true -cp "$leincp" clojure.main "$here/released.clj" "$result/released.json"
