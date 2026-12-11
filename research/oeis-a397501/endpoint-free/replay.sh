#!/usr/bin/env bash
set -euo pipefail

if (( $# != 1 && $# != 4 )); then
  echo 'usage: replay.sh FORMAL_CONJECTURES [STATEMENT R1 R1_H2_R1]' >&2
  exit 2
fi
fc=$(realpath -e -- "$1")
work=$(cd "$(dirname "$0")" && pwd -P)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$fc/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474

build=$(mktemp -d "${TMPDIR:-/var/tmp}/a397501-interior-replay.XXXXXX")
trap 'rm -rf -- "$build"' EXIT
mkdir -p "$build/sources" "$build/objects"
modules=(Interior CofactorCertificates Carry PascalCarry)
dependencies=()
if (( $# == 4 )); then
  test "$(git hash-object --no-filters "$2")" = 0535a58751653898dac7ce7d3e181985d72ffc26
  test "$(git hash-object --no-filters "$3")" = d4c10f9b789803592d806f1625cde4cb4fb499ec
  test "$(git hash-object --no-filters "$4")" = 3bdb00def2e88365e1f7caed0a1ca78d5f399b3d
  dependencies=(OMAStatements/S_oeis_a397501 OMAReductions/R_oeis_a397501_R1
    OMAReductions/R_oeis_a397501_R1_H2_R1)
  mkdir -p "$build"/{sources,objects}/{OMAStatements,OMAReductions}
  cp -- "$2" "$build/sources/${dependencies[0]}.lean"
  cp -- "$3" "$build/sources/${dependencies[1]}.lean"
  cp -- "$4" "$build/sources/${dependencies[2]}.lean"
  modules+=(OfficialBridge)
fi

for module in "${modules[@]}"; do
  cp -- "$work/proof/$module.lean" "$build/sources/$module.lean"
done
axioms="$build/sources/CheckAxioms.lean"
printf 'import %s\n' "${modules[@]}" > "$axioms"
cat >> "$axioms" <<'LEAN'
#print axioms A397501Interior.cofactor_congruences
#print axioms A397501Interior.cofactor_small_weight
#print axioms A397501Interior.cofactor_exact_quarter
#print axioms A397501Interior.no_interior_pair_prime_power_cofactor
#print axioms A397501Interior.cofactor_pairs_nonempty
#print axioms A397501Interior.no_interior_pair_certified_family
#print axioms A397501Interior.exists_subset_sum_zmod
#print axioms A397501Interior.lift_sum_one_power
#print axioms A397501Interior.choose_fresh_layer_unit
#print axioms A397501Interior.interior_mod_prime_pow_iff
LEAN
if (( $# == 4 )); then
  cat >> "$axioms" <<'LEAN'
#print axioms A397501Interior.official_leaf_iff
#print axioms A397501Interior.official_leaf_iff_residual
#print axioms A397501Interior.official_leaf_iff_after_interior_compression
#print axioms A397501Interior.example_strict_133
LEAN
fi

cd "$fc"
lake env bash -euc '
  build=$1
  dep_count=$2
  shift 2
  export LEAN_PATH="$build/objects:$LEAN_PATH"
  lean --version
  lean --version | rg -q "version 4\.33\.1"
  while (( dep_count > 0 )); do
    lean --root="$build/sources" -o "$build/objects/$1.olean" "$build/sources/$1.lean"
    shift
    dep_count=$((dep_count - 1))
  done
  for module in "$@"; do
    lean -DwarningAsError=true --root="$build/sources" -o "$build/objects/$module.olean" "$build/sources/$module.lean"
    leanchecker --verbose "$module"
    printf "%s leanchecker exit 0\n" "$module"
  done
  lean -DwarningAsError=true --root="$build/sources" "$build/sources/CheckAxioms.lean"
' -- "$build" "${#dependencies[@]}" "${dependencies[@]}" "${modules[@]}"
