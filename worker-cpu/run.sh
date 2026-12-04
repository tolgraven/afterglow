#!/usr/bin/env bash
set -euo pipefail
umask 077

usage() {
  cat <<'HELP'
Usage: ./run.sh

Replay the pinned rich-keyhole capture with worker CPU and JFR summaries.
Requires JDK 21, Git 2.38+ and Leiningen 2.13.1+. The first run needs Git and
Maven access. No physical or network output transport is started.

Optional variables:
  JAVA_CMD                          Use a specific Java executable.
  TOLGLOW_1016_TOLGLOW_URL            Source mirror with the pinned Tolglow commit.
  TOLGLOW_1016_AFTERGLOW_URL          Source mirror with the pinned Afterglow commit.
  TOLGLOW_1016_LEIN_OFFLINE=1         Resolve dependencies from a populated cache.
  TOLGLOW_1016_GC_OUTPUT               Keep a private GC/allocations JFR beneath this directory.
  TMPDIR                            Select a writable location for temporary files.
HELP
}

if [[ $# -eq 1 && ( $1 == -h || $1 == --help ) ]]; then
  usage
  exit 0
fi
if [[ $# -ne 0 ]]; then
  usage >&2
  exit 64
fi

java_cmd="${JAVA_CMD:-java}"
for cmd in git lein nice "$java_cmd"; do
  if ! command -v "$cmd" >/dev/null; then
    printf 'Missing command: %s\n' "$cmd" >&2
    exit 64
  fi
done
java_version=$("$java_cmd" -version 2>&1)
if [[ $java_version != *'version "21.'* ]]; then
  printf 'Select JDK 21 before running the replay.\n' >&2
  exit 64
fi

readonly tolglow_commit=8d753f839344f0b9fe7f09784648443432f6b8cf
readonly afterglow_commit=82f36d598577a91eccdb5c46bc70bfca1e6b713c
tolglow_url="${TOLGLOW_1016_TOLGLOW_URL:-https://github.com/tolgraven/tolglow.git}"
afterglow_url="${TOLGLOW_1016_AFTERGLOW_URL:-https://github.com/tolgraven/afterglow.git}"
here=$(cd "$(dirname "$BASH_SOURCE")" && pwd -P)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/tolglow-1016-worker-cpu.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
mkdir "$scratch/cache" "$scratch/java"
export XDG_CACHE_HOME="$scratch/cache"
export AFTERGLOW_ROOT="$scratch/afterglow"
export JAVA_CMD="$java_cmd"
unset TOLGLOW_1016_GC_CAPTURE_FILE
if [[ -n "${TOLGLOW_1016_GC_OUTPUT:-}" ]]; then
  capture_parent=$(cd -- "$TOLGLOW_1016_GC_OUTPUT" && pwd -P)
  capture_dir=$(mktemp -d "$capture_parent/worker-gc.XXXXXX")
  export TOLGLOW_1016_GC_CAPTURE_FILE="$capture_dir/replay.jfr"
  printf 'Private JFR destination %s\n' "$TOLGLOW_1016_GC_CAPTURE_FILE" >&2
fi

prepare_source() {
  local directory=$1 url=$2 commit=$3
  shift 3
  git init --quiet "$directory"
  git -C "$directory" config core.autocrlf false
  git -C "$directory" remote add origin "$url"
  git -C "$directory" config remote.origin.promisor true
  git -C "$directory" config remote.origin.partialCloneFilter blob:none
  git -C "$directory" fetch --quiet --depth=1 --no-tags --no-recurse-submodules --filter=blob:none origin "$commit"
  git -C "$directory" sparse-checkout set --no-cone -- "$@"
  git -C "$directory" -c advice.detachedHead=false checkout --quiet --detach "$commit"
  if [[ $(git -C "$directory" rev-parse HEAD) != "$commit" ]]; then
    printf 'Unexpected revision in replay source.\n' >&2
    exit 1
  fi
}

tolglow="$scratch/tolglow"
prepare_source "$tolglow" "$tolglow_url" "$tolglow_commit" \
  /project.clj /src/ /test/ /dev/ /resources/ /docs/research/native-agent/
prepare_source "$AFTERGLOW_ROOT" "$afterglow_url" "$afterglow_commit" /project.clj /src/ /resources/

cd "$tolglow"
if [[ "${TOLGLOW_1016_LEIN_OFFLINE:-0}" == 1 ]]; then
  nice -n 8 lein -o classpath "$scratch/classpath"
else
  nice -n 8 lein classpath "$scratch/classpath"
fi
classpath=$(cat "$scratch/classpath")
if [[ -z $classpath ]]; then
  printf 'Leiningen returned an empty classpath.\n' >&2
  exit 1
fi

printf 'tolglow=%s afterglow=%s\n' "$tolglow_commit" "$afterglow_commit"
printf 'host=%s\n%s\n' "$(uname -sm)" "$java_version"
replay_args=(nice -n 8 "$java_cmd" "-Djava.io.tmpdir=$scratch/java" -Djava.awt.headless=true
             -XX:TieredStopAtLevel=1 -XX:ActiveProcessorCount=2 -Xms128m -Xmx1024m
             -cp "$classpath" clojure.main "$here/replay.clj")
if command -v timeout >/dev/null; then
  timeout -k 5s 145s "${replay_args[@]}"
elif command -v gtimeout >/dev/null; then
  gtimeout -k 5s 145s "${replay_args[@]}"
else
  "${replay_args[@]}"
fi
