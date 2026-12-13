#!/usr/bin/env bash
# Run from a clean or populated copy of this directory with a matching mathlib cache.
set -euo pipefail
if [[ $# != 1 ]]; then echo "Usage: bash replay.sh /path/to/mathlib4" >&2; exit 2; fi
ml=$(cd "$1" && pwd)
cd "$(dirname "$0")"
test "$(lean --short-version)" = 4.19.0
test "$(cat "$ml/lean-toolchain")" = "$(cat lean-toolchain)"
test -f "$ml/.lake/build/lib/lean/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.olean"
if test -f SOURCE.sha256; then sha256sum -c SOURCE.sha256; fi
(cd "$ml" && sha256sum -c -) < mathlib.sha256
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$ml/.lake/build/lib/lean"
for d in "$ml"/.lake/packages/*; do
  LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
done
lean --version
lean --githash
for mod in RelocatedPath Pieces Regression; do
  echo "Checking $mod.lean"
  lean -t0 -DwarningAsError=true -o "$work/$mod.olean" "$mod.lean"
done
lean -t0 -DwarningAsError=true Audit.lean | tee "$work/axioms.log"
python3 audit.py "$work/axioms.log"
