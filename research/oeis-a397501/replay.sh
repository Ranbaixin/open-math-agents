#!/usr/bin/env bash
set -euo pipefail
if (( $# != 1 )); then
  echo 'usage: replay.sh /path/to/formal-conjectures' >&2
  exit 2
fi
fc=$(realpath -e -- "$1")
case_dir=$(cd "$(dirname "$0")" && pwd -P)
repo=$(cd "$case_dir/../.." && pwd -P)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$fc/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
statement="$repo/statements/oeis-a397501.lean"
reduction="$repo/reductions/oeis-a397501.R1.lean"
test "$(git hash-object --no-filters "$statement")" = 0535a58751653898dac7ce7d3e181985d72ffc26
test "$(git hash-object --no-filters "$reduction")" = d4c10f9b789803592d806f1625cde4cb4fb499ec
build=$(mktemp -d "${TMPDIR:-/var/tmp}/a397501-replay.XXXXXX")
trap 'rm -rf -- "$build"' EXIT
mkdir -p "$build"/{sources,objects}/{OMAStatements,OMAReductions}
cp "$statement" "$build/sources/OMAStatements/S_oeis_a397501.lean"
cp "$reduction" "$build/sources/OMAReductions/R_oeis_a397501_R1.lean"
for module in Folded Certificate ExpZeros Spectral Periodic; do
  cp "$case_dir/proof/$module.lean" "$build/sources/$module.lean"
done
cd "$fc"
lake env bash -euc '
  build=$1
  export LEAN_PATH="$build/objects:$LEAN_PATH"
  lean --version
  lean --version | grep -q "version 4\.33\.1"
  for module in OMAStatements/S_oeis_a397501 OMAReductions/R_oeis_a397501_R1; do
    lean --root="$build/sources" -o "$build/objects/$module.olean" "$build/sources/$module.lean"
  done
  for module in Folded Certificate ExpZeros Spectral Periodic; do
    lean -DwarningAsError=true --root="$build/sources" -o "$build/objects/$module.olean" "$build/sources/$module.lean"
    leanchecker --verbose "$module"
    printf "%s leanchecker exit 0\n" "$module"
  done
' -- "$build"
