#!/usr/bin/env bash
set -euo pipefail
umask 077

if [[ ${1:-} == --help ]]; then
  cat <<'HELP'
Usage: ./run.sh [--smoke]

Run the stock rich-keyhole fixture against baseline, candidate, candidate, then
baseline in fresh JVMs. Wall-clock and allocation rehearsals are distinct.
Requires HotSpot JDK 21, Git, and Leiningen 2.13.1+ (or KEYHOLE_CLASSPATH).
The first run needs source and Maven access. No lighting transport is started.

  TMPDIR                          Writable location for disposable source and captures
  JAVA_CMD, LEIN_CMD              Choose Java or Leiningen
  KEYHOLE_TOLGLOW_REPO            Local Git source mirror with the pinned commit
  KEYHOLE_AFTERGLOW_REPO          Local Git source mirror with the pinned commit
  KEYHOLE_LEIN_OFFLINE=1          Resolve dependencies offline
  KEYHOLE_CLASSPATH               File of colon-delimited offline classpath entries
                                   @TOLGLOW@ and @AFTERGLOW@ mark the source roots
  KEYHOLE_RECEIPTS                 Existing directory for sanitized EDN rows

--smoke runs a single baseline JVM with one rehearsal per profile and no warmup.
HELP
  exit
fi
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --smoke ) ]]; then
  printf 'Use ./run.sh --help.\n' >&2
  exit 64
fi

java_cmd=${JAVA_CMD:-java}
lein_cmd=${LEIN_CMD:-lein}
java_version=$("$java_cmd" -version 2>&1)
if [[ $java_version != *'version "21.'* ]]; then
  printf 'Select JDK 21 via JAVA_CMD.\n' >&2
  exit 64
fi

readonly tolglow_pin=8d753f839344f0b9fe7f09784648443432f6b8cf
readonly afterglow_pin=82f36d598577a91eccdb5c46bc70bfca1e6b713c
readonly baseline=3261bae1095ad10cc54da229b08ed29c85299542
readonly baseline_blob=77d309fb1a1f1e5c5062e4a7652e5a9b4953466b
readonly candidate=27ed5055fdd1b3dcc9ffcbe6c2d6a7b17a56a927
readonly candidate_blob=7ca21d19f3ee421b43a44e81cc2178e59c3f36ef
readonly evaluator=src/afterglow/render/ir.clj
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/keyhole-217.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
tolglow="$scratch/tolglow"
export AFTERGLOW_ROOT="$scratch/afterglow"
export XDG_CACHE_HOME="$scratch/cache"
mkdir "$XDG_CACHE_HOME"
if [[ -n ${KEYHOLE_RECEIPTS:-} ]]; then
  KEYHOLE_RECEIPTS=$(cd "$KEYHOLE_RECEIPTS" && pwd -P)
fi
if [[ -n ${KEYHOLE_CLASSPATH:-} ]]; then
  KEYHOLE_CLASSPATH=$(cd "$(dirname "$KEYHOLE_CLASSPATH")" && pwd -P)/$(basename "$KEYHOLE_CLASSPATH")
fi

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

cp "$AFTERGLOW_ROOT/$evaluator" "$scratch/baseline.clj"
[[ $(git hash-object "$scratch/baseline.clj") == "$baseline_blob" ]]
(
  cd "$AFTERGLOW_ROOT"
  git apply --check "$here/operand-evaluator.patch"
  git apply "$here/operand-evaluator.patch"
)
mv "$AFTERGLOW_ROOT/$evaluator" "$scratch/candidate.clj"
[[ $(git hash-object "$scratch/candidate.clj") == "$candidate_blob" ]]
cp "$scratch/baseline.clj" "$AFTERGLOW_ROOT/$evaluator"

cd "$tolglow"
if [[ -n ${KEYHOLE_CLASSPATH:-} ]]; then
  classpath=$(<"$KEYHOLE_CLASSPATH")
  classpath=${classpath//@TOLGLOW@/$tolglow}
  classpath=${classpath//@AFTERGLOW@/$AFTERGLOW_ROOT}
else
  lein_flags=()
  if [[ ${KEYHOLE_LEIN_OFFLINE:-0} == 1 ]]; then
    lein_flags+=(-o)
  fi
  "$lein_cmd" "${lein_flags[@]}" classpath "$scratch/classpath"
  classpath=$(<"$scratch/classpath")
fi
[[ -n $classpath ]]

printf 'tolglow=%s afterglow=%s baseline=%s candidate=%s\n' "$tolglow_pin" "$afterglow_pin" "$baseline" "$candidate"
printf 'baseline_blob=%s candidate_blob=%s\n' "$baseline_blob" "$candidate_blob"
printf 'host=%s\n%s\n' "$(uname -sm)" "$java_version"

run_arm() {
  local label=$1 arm=$2 repeats=$3 warmups=$4
  cp "$scratch/$arm.clj" "$AFTERGLOW_ROOT/$evaluator"
  local java_tmp="$scratch/$label-java" capture="$scratch/$label-capture" receipt="$scratch/$label.edn"
  mkdir "$java_tmp"
  local replay=(nice -n 8 "$java_cmd" "-Djava.io.tmpdir=$java_tmp" -Djava.awt.headless=true
                -XX:TieredStopAtLevel=1 -XX:ActiveProcessorCount=2 -Xms128m -Xmx1024m
                -cp "$classpath" clojure.main "$here/replay.clj" "$capture" "$receipt" "$label" "$repeats" "$warmups")
  local result=0
  if command -v timeout >/dev/null; then
    timeout -k 5s 180s "${replay[@]}" || result=$?
  elif command -v gtimeout >/dev/null; then
    gtimeout -k 5s 180s "${replay[@]}" || result=$?
  else
    "${replay[@]}" || result=$?
  fi
  if [[ $result != 0 && $result != 3 ]]; then
    exit "$result"
  fi
  if [[ -n ${KEYHOLE_RECEIPTS:-} ]]; then
    cp "$receipt" "$KEYHOLE_RECEIPTS/"
  fi
  if [[ $result == 3 ]]; then
    compare_result=1
  fi
}

compare_arm() {
  local label=$1 kind frame name matched
  local verdict=0
  for kind in cpu artdmx; do
    matched=0
    for ((frame=1; frame<=40; frame+=1)); do
      printf -v name '%02d.%s' "$frame" "$kind"
      if cmp -s "$scratch/baseline-1-capture/$name" "$scratch/$label-capture/$name"; then
        matched=$((matched + 1))
      else
        printf '%s %s frame %d missing or different\n' "$label" "$kind" "$frame" >&2
        verdict=1
      fi
    done
    printf '%s %s full-byte match %d/40\n' "$label" "$kind" "$matched"
  done
  return "$verdict"
}

compare_result=0
if [[ ${1:-} == --smoke ]]; then
  run_arm baseline-smoke baseline 1 0
else
  run_arm baseline-1 baseline 5 2
  run_arm candidate-1 candidate 5 2
  run_arm candidate-2 candidate 5 2
  run_arm baseline-2 baseline 5 2
  for label in candidate-1 candidate-2 baseline-2; do
    compare_arm "$label" || compare_result=1
  done
fi
exit "$compare_result"
