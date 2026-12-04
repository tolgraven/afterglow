#!/usr/bin/env bash
set -euo pipefail
umask 077

if [[ $# -ne 1 || $1 == --help ]]; then
  printf '%s\n' 'Usage: ./run.sh /path/to/stage-receipt.edn' \
    'See the sibling evaluator-ab launcher for JAVA_CMD, LEIN_CMD, TMPDIR, KEYHOLE_CLASSPATH,' \
    'KEYHOLE_LEIN_OFFLINE, KEYHOLE_TOLGLOW_REPO and KEYHOLE_AFTERGLOW_REPO.'
  exit
fi
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
prior=$(cd "${KEYHOLE_AB_SOURCE:-$here/../evaluator-ab}" && pwd -P)
results=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
java_cmd=${JAVA_CMD:-java}
lein_cmd=${LEIN_CMD:-lein}
java_version=$("$java_cmd" -version 2>&1)
[[ $java_version == *'version "21.'* ]]

readonly tolglow_pin=8d753f839344f0b9fe7f09784648443432f6b8cf
readonly afterglow_pin=82f36d598577a91eccdb5c46bc70bfca1e6b713c
readonly candidate_blob=7ca21d19f3ee421b43a44e81cc2178e59c3f36ef
readonly evaluator=src/afterglow/render/ir.clj
scratch=$(mktemp -d "${TMPDIR:-/tmp}/keyhole-217-stages.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
tolglow="$scratch/tolglow"
export AFTERGLOW_ROOT="$scratch/afterglow"
export XDG_CACHE_HOME="$scratch/cache"
mkdir "$XDG_CACHE_HOME" "$scratch/java"

prepare_source() {
  local directory=$1 source=$2 pin=$3 fallback=$4
  shift 4
  mkdir "$directory"
  if [[ -n $source ]]; then
    GIT_NO_LAZY_FETCH=1 git -C "$source" archive "$pin" "$@" | tar -xf - -C "$directory"
  else
    git -C "$directory" init --quiet
    git -C "$directory" -c core.autocrlf=false fetch --quiet --depth=1 --no-tags --no-recurse-submodules "$fallback" "$pin"
    git -C "$directory" archive "$pin" "$@" | tar -xf - -C "$directory"
  fi
}

prepare_source "$tolglow" "${KEYHOLE_TOLGLOW_REPO:-}" "$tolglow_pin" \
  https://github.com/tolgraven/tolglow.git project.clj src test dev resources docs/research/native-agent
prepare_source "$AFTERGLOW_ROOT" "${KEYHOLE_AFTERGLOW_REPO:-}" "$afterglow_pin" \
  https://github.com/tolgraven/afterglow.git project.clj src resources
(cd "$AFTERGLOW_ROOT" && git apply "$prior/operand-evaluator.patch")
[[ $(git hash-object "$AFTERGLOW_ROOT/$evaluator") == "$candidate_blob" ]]
# Reuse the stock fixture verification and stopwatch definitions, then use the stage entry point.
awk '/^\(let \[\[capture-dir samples-path/ {found=1; exit} {print} END {if (!found) exit 3}' \
  "$prior/replay.clj" >"$scratch/replay.clj"
cat "$here/stages.clj" >>"$scratch/replay.clj"

if [[ -n ${KEYHOLE_CLASSPATH:-} ]]; then
  classpath=$(<"$KEYHOLE_CLASSPATH")
  classpath=${classpath//@TOLGLOW@/$tolglow}
  classpath=${classpath//@AFTERGLOW@/$AFTERGLOW_ROOT}
fi
cd "$tolglow"
if [[ -z ${classpath:-} ]]; then
  lein_flags=()
  if [[ ${KEYHOLE_LEIN_OFFLINE:-0} == 1 ]]; then
    lein_flags+=(-o)
  fi
  "$lein_cmd" "${lein_flags[@]}" classpath "$scratch/classpath"
  classpath=$(<"$scratch/classpath")
fi
printf 'tolglow=%s afterglow=%s candidate_blob=%s\n%s\n' "$tolglow_pin" "$afterglow_pin" "$candidate_blob" "$java_version"
args=(nice -n 8 "$java_cmd" "-Djava.io.tmpdir=$scratch/java" -Djava.awt.headless=true
      -XX:TieredStopAtLevel=1 -XX:ActiveProcessorCount=2 -Xms128m -Xmx1024m
      -cp "$classpath" clojure.main "$scratch/replay.clj" "$scratch/capture" "$results")
if command -v timeout >/dev/null; then
  timeout -k 5s 145s "${args[@]}"
elif command -v gtimeout >/dev/null; then
  gtimeout -k 5s 145s "${args[@]}"
else
  "${args[@]}"
fi
