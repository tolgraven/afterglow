#!/usr/bin/env bash
set -euo pipefail

if (( $# != 4 )) || [[ $4 != baseline && $4 != candidate ]]; then
  printf 'Usage: %s TOLGLOW_REPO AFTERGLOW_REPO AFTERGLOW_REV baseline|candidate\n' "$0" >&2
  exit 2
fi

evidence_dir=$(cd "$(dirname "$0")" && pwd)
tolglow_revision=$(git -C "$1" rev-parse 'fc2ad9d36b7bbbf0f71f3fc0d315710581dadb92^{commit}')
afterglow_revision=$(git -C "$2" rev-parse "$3^{commit}")
scratch=$(mktemp -d "${TMPDIR:-/tmp}/afterglow-211-replay.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
mkdir "$scratch/tolglow" "$scratch/afterglow"

printf 'Tolglow %s\nAfterglow %s\n' "$tolglow_revision" "$afterglow_revision"
git -C "$1" archive "$tolglow_revision" project.clj dev/tolglow/build_manifest.clj src resources |
  tar -x -C "$scratch/tolglow"
git -C "$2" archive "$afterglow_revision" project.clj src resources |
  tar -x -C "$scratch/afterglow"

cd "$scratch/tolglow"
export AFTERGLOW_ROOT="$scratch/afterglow"
if [[ -n ${REPLAY_DEPENDENCY_JARS:-} ]]; then
  classpath="src:src/shared:resources:$AFTERGLOW_ROOT/src:$AFTERGLOW_ROOT/resources:$REPLAY_DEPENDENCY_JARS"
else
  classpath=$(lein classpath)
fi
java -Djava.awt.headless=true -Djava.io.tmpdir="$scratch" -Xmx1300m -cp "$classpath" \
  clojure.main "$evidence_dir/replay.clj" "$4"
