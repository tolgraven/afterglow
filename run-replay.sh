#!/usr/bin/env bash
# Run the archived #111 experiment on a pinned Afterglow checkout.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "${1:?pass an Afterglow repository and a new output directory}" rev-parse --show-toplevel)
mkdir "${2:?pass a new output directory}"
out=$(cd "$2" && pwd)
revision=4463c67c4158d02cee39041abb25bc2f230a2999
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
source="$scratch/afterglow"
mkdir -p "$source" "$scratch/candidate/afterglow/runtime/keyframes"
git clone --quiet --shared --no-checkout "$repo" "$source"
git -C "$source" sparse-checkout set src resources dev test
git -C "$source" checkout --quiet --detach "$revision"
cp "$source/src/afterglow/runtime/keyframes/values.clj" "$scratch/candidate/afterglow/runtime/keyframes/"
(cd "$scratch/candidate" && patch -s -p2 < "$here/validator.patch")
python3 - "$here/input.csv" <<'PY'
import hashlib, pathlib, sys
expected = 'be4fccdcd61fa06b3144d66dd3801e1899b90c59b0d642cc1f2889259c915112'
if hashlib.sha256(pathlib.Path(sys.argv[1]).read_bytes()).hexdigest() != expected:
    sys.exit('Input capture checksum mismatch')
PY

if [[ -n ${AFTERGLOW_CLASSPATH_FILE:-} ]]; then
  cp "$AFTERGLOW_CLASSPATH_FILE" "$scratch/classpath"
else
  (cd "$source" && lein classpath) >"$scratch/classpath"
fi
jars=$(python3 - "$scratch/classpath" <<'PY'
import os, pathlib, sys
paths = pathlib.Path(sys.argv[1]).read_text().strip().split(os.pathsep)
jars = [p for p in paths if p.endswith('.jar')]
if not jars or not all(pathlib.Path(p).is_file() for p in jars):
    sys.exit('Resolve the pinned project dependencies with Leiningen before running the replay')
print(os.pathsep.join(jars))
PY
)
classpath="$source/src:$source/resources:$source/dev:$source/test:$jars"
for trial in reference candidate; do
  selected="$classpath"
  if [[ "$trial" == candidate ]]; then selected="$scratch/candidate:$selected"; fi
  java -Djava.awt.headless=true -XX:ActiveProcessorCount=2 -Xmx512m -cp "$selected" clojure.main \
    "$here/replay.clj" "$here/input.csv" "$out/$trial" >"$out/$trial.log" 2>&1 || { tail -12 "$out/$trial.log"; exit 1; }
done
for suffix in trace.csv dmx.bin native.bin; do cmp "$out/reference-$suffix" "$out/candidate-$suffix"; done
python3 - "$out" <<'PY'
import hashlib, pathlib, sys
expected = {
    'trace.csv': '2c311a3f501551036b73af0b170d9e235c20620896041d8f06ca0bee60d697f8',
    'dmx.bin': '3dda006c1663af9aa27692ca4e5df53264053033adba421ad51f43441ed9ac3d',
    'native.bin': '775890787590b84047fa6b8ffb3747a430c82232e81bc8b1f75631b10577dd19',
}
for suffix, digest in expected.items():
    p = pathlib.Path(sys.argv[1]) / ('reference-' + suffix)
    actual = hashlib.sha256(p.read_bytes()).hexdigest()
    if actual != digest:
        sys.exit(f'{p.name} differs from the original capture: {actual}')
    print(p.name, p.stat().st_size, actual)
PY
