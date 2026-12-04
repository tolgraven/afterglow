#!/usr/bin/env bash
set -euo pipefail

if (( $# != 3 )); then
  printf 'Usage: CLOJURE_CP=... %s BASE_SOURCE_PATH HEAD_SOURCE_PATH OUTPUT_DIR\n' "$0" >&2
  exit 2
fi
: "${CLOJURE_CP:?Set CLOJURE_CP to the Clojure 1.12.7, spec.alpha, and core.specs.alpha JARs}"
benchmark_dir=$(cd -- "$(dirname -- "$0")" && pwd)
base_src=$(cd -- "$1" && pwd)
head_src=$(cd -- "$2" && pwd)
output_dir=$3
java_bin=${JAVA_BIN:-java}
warmups=${WARMUP_BATCHES:-40}
samples=${SAMPLE_BATCHES:-120}
calls=${CALLS_PER_BATCH:-12032}

mkdir -p -- "$output_dir"
"$java_bin" -version > "$output_dir/environment.log" 2>&1
uname -a >> "$output_dir/environment.log"
if command -v lscpu >/dev/null 2>&1; then
  lscpu >> "$output_dir/environment.log"
fi
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum "$base_src/afterglow/render/ir.clj" "$head_src/afterglow/render/ir.clj" \
    >> "$output_dir/environment.log"
fi

run_fork() {
  local name=$1 src=$2 order=$3
  printf 'Starting %s (%s case order)\n' "$name" "$order" >&2
  "$java_bin" -Xms512m -Xmx512m -XX:ActiveProcessorCount=2 -XX:+UseG1GC \
    -Djava.awt.headless=true -cp "$src:$CLOJURE_CP" clojure.main \
    "$benchmark_dir/evaluator.clj" "$warmups" "$samples" "$calls" "$order" \
    > "$output_dir/$name.tsv" 2> "$output_dir/$name.log"
}
run_fork base-1 "$base_src" forward
run_fork head-1 "$head_src" forward
run_fork head-2 "$head_src" reverse
run_fork base-2 "$base_src" reverse
python3 "$benchmark_dir/summarize.py" "$output_dir" | tee "$output_dir/summary.tsv"
