#!/usr/bin/env bash
set -euo pipefail

bundle=$(cd "$(dirname "$0")" && pwd)
pixels=${1:-256}
case "$pixels" in
  256|20000) ;;
  *) echo "Choose 256 or 20000 pixels" >&2; exit 2 ;;
esac
mkdir "${2:?pass a new output directory after the pixel count}"
out=$(cd "$2" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

checkout() {
  local url=$1 rev=$2 destination=$3
  git init --quiet "$destination"
  git -C "$destination" sparse-checkout set src dev resources test
  git -C "$destination" fetch --quiet --depth=1 "$url" "$rev"
  git -C "$destination" checkout --quiet --detach FETCH_HEAD
  test "$(git -C "$destination" rev-parse HEAD)" = "$rev"
}

afterglow=${AFTERGLOW_REPOSITORY:-https://github.com/tolgraven/afterglow.git}
tolglow=${TOLGLOW_REPOSITORY:-https://github.com/tolgraven/tolglow.git}
checkout "$afterglow" b9c3ccd29a9ec02b97b6f260e36c4d72460e8ace "$scratch/afterglow"
checkout "$tolglow" 98c7b27f631ee07b8902a43b86c88521f2f8a7c0 "$scratch/tolglow"
git -C "$scratch/afterglow" fetch --quiet --depth=1 "$afterglow" f972f07ef74b04b2f5f6de2eee138ec44ffe5948
mkdir -p "$scratch/reference/afterglow/render"
for unit in coverage frame; do
  git -C "$scratch/afterglow" show "FETCH_HEAD:src/afterglow/render/$unit.clj" > "$scratch/reference/afterglow/render/$unit.clj"
done

export AFTERGLOW_ROOT="$scratch/afterglow"
classpath=$(cd "$scratch/tolglow" && lein classpath)
for variant in reference candidate; do
  selected=$classpath
  if [[ $variant == reference ]]; then selected="$scratch/reference:$classpath"; fi
  COVERAGE_VARIANT=$variant java -Xmx1g -XX:ActiveProcessorCount=2 -Djava.awt.headless=true \
    -cp "$selected" clojure.main "$bundle/replay.clj" replay overlap,disjoint,canonical \
    "$pixels" "$out/replay-$variant" 0 0 > "$out/$variant.log" 2>&1 || { tail -16 "$out/$variant.log"; exit 1; }
done
python3 "$bundle/summarize.py" --results "$out" replay overlap disjoint canonical
