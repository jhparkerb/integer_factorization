#!/usr/bin/env bash
# Compile all files (in dependency order) against the local Mathlib, producing .olean files
# in ./build so that files can import each other. Usage: ./build.sh [File ...]
set -e
MATHLIB=${MATHLIB:-$HOME/src/mathlib4}
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$HERE/build/IntegerFactorization"
ORDER="Statement Elementary Dixon Asymptotics Driver PinnedMod3 Lattice2 Prop22 Prop22LLL Prop23Comb Prop23 IrredCount Prop25 Lemma52"
[ $# -gt 0 ] && ORDER="$*"
MLPATH=$(cd "$MATHLIB" && lake env printenv LEAN_PATH)
export LEAN_PATH="$HERE/build:$MLPATH"
for f in $ORDER; do
  echo "== $f"
  lean -o "$HERE/build/IntegerFactorization/$f.olean" "$HERE/IntegerFactorization/$f.lean"
done
