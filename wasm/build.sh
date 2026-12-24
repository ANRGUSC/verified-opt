#!/bin/bash
# Compile the WebAssembly programs and lift them with the pinned wasm2lean.
# With --check, fail if a committed file would change.
set -euo pipefail
cd "$(dirname "$0")"
lifter=${WASM2LEAN:-.lake/packages/wasm2lean}
out=.
[ "${1:-}" = --check ] && out=$(mktemp -d)
mkdir -p "$out/Modules"
for f in programs/mean2 programs/mean16 candidates/mean16_packed; do
  name=$(basename "$f"); symbol=${name%%_*}
  module=$(echo "$name" | sed -E 's/(^|_)([a-z])/\U\2/g')
  clang-18 --target=wasm32 -O2 -nostdlib -ffreestanding -fno-builtin -I../programs \
    -Wl,--no-entry -Wl,--export="$symbol" -Wl,--strip-all -o "$out/Modules/$module.wasm" "../$f.c"
  PYTHONPATH="$lifter" python3 -m wasm2lean lift "$out/Modules/$module.wasm" -o "$out/Modules/$module.lean" -n "$module"
done
[ "$out" = . ] || diff -r "$out/Modules" Modules
