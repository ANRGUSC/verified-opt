#!/bin/bash
# Lift the kept programs with the pinned rv2lean and compare with our modules.
# Lean checks that both images are equal and that the contract therefore holds
# for the image that rv2lean extracted and translated.
set -euo pipefail
cd "$(dirname "$0")/.."
rv=$PWD/.lake/packages/rv2lean
out=$PWD/build/rv2lean
mkdir -p "$out"
for p in mean2/carryless:Mean2 mean16/packed:Mean16 mean16/loop:Mean16 fir5/clang_O3:Fir5 fir5/funnel:Fir5 fir5/loop:Fir5 fir5/loop2:Fir5; do
  path=${p%:*}; contract=${p#*:}; name=${path/\//_}
  python3 "$rv/bin/rv2lean" "artifacts/$path.elf" "$out/Lifted.lean" --state-only
  sed -n '/^namespace Lifted/,/^end Lifted/p' "$out/Lifted.lean" > "$out/body"
  steps=$(grep -oE 'Implements image [0-9]+' "Binaries/$name.lean" | grep -oE '[0-9]+$')
  {
    echo "import RV2Lean.Rules"
    grep '^import' "Binaries/$name.lean"
    echo "open Machine.RiscV RV2Lean"
    cat "$out/body"
    grep -v '^import' "Binaries/$name.lean"
    echo "theorem same : Lifted.image = Binaries.$name.image := rfl"
    echo "theorem lifted_correct : VerifiedOpt.$contract.Implements Lifted.image $steps := same ▸ Binaries.$name.correct"
    echo "#check @Lifted.correspondence"
    echo "#print axioms lifted_correct"
  } > "$out/$name.lean"
  lake env lean "$out/$name.lean" | grep -v '^$'
done
