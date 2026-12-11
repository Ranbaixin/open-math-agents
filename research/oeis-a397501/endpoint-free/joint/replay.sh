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

build=$(mktemp -d "${TMPDIR:-/var/tmp}/a397501-joint-replay.XXXXXX")
trap 'rm -rf -- "$build"' EXIT
mkdir -p "$build"/{sources,objects}/{OMAStatements,OMAReductions}
cp "$work/../proof/Interior.lean" "$build/sources/"
dependencies=(Interior)
modules=(PrimeInteraction PowerOfTwoInteraction MixedDigitInteraction ModularExhaustion)
if (( $# == 4 )); then
  test "$(git hash-object --no-filters "$2")" = 0535a58751653898dac7ce7d3e181985d72ffc26
  test "$(git hash-object --no-filters "$3")" = d4c10f9b789803592d806f1625cde4cb4fb499ec
  test "$(git hash-object --no-filters "$4")" = 3bdb00def2e88365e1f7caed0a1ca78d5f399b3d
  cp "$2" "$build/sources/OMAStatements/S_oeis_a397501.lean"
  cp "$3" "$build/sources/OMAReductions/R_oeis_a397501_R1.lean"
  cp "$4" "$build/sources/OMAReductions/R_oeis_a397501_R1_H2_R1.lean"
  cp "$work/../proof/"{CofactorCertificates,OfficialBridge}.lean "$build/sources/"
  dependencies+=(OMAStatements/S_oeis_a397501 OMAReductions/R_oeis_a397501_R1
    OMAReductions/R_oeis_a397501_R1_H2_R1 CofactorCertificates OfficialBridge)
  modules+=(OfficialJointExamples)
fi

for module in "${modules[@]}"; do
  cp "$work/proof/$module.lean" "$build/sources/"
done
axioms="$build/sources/CheckAxioms.lean"
printf 'import %s\n' "${modules[@]}" > "$axioms"
cat >> "$axioms" <<'LEAN'
#print axioms A397501Interior.weight_eq_folded
#print axioms A397501Interior.choose_modEq_split_pow
#print axioms A397501Interior.first_two_counts
#print axioms A397501Interior.no_interior_pair_two_prime_powers
#print axioms A397501Interior.no_interior_pair_binary_upper_digit
#print axioms A397501Interior.no_interior_pair_mixed_digits
#print axioms A397501Interior.no_interior_pair_747_two_primes
#print axioms A397501Interior.no_interior_pair_of_modular_certificate
#print axioms A397501Interior.no_interior_pair_747
#print axioms A397501Interior.no_interior_pair_1189
LEAN
if (( $# == 4 )); then
  cat >> "$axioms" <<'LEAN'
#print axioms A397501Interior.strict_joint_example_747
#print axioms A397501Interior.strict_joint_example_1189
#print axioms A397501Interior.official_leaf_iff_after_joint_projections
LEAN
fi

cd "$fc"
lake env bash -euc '
  build=$1
  dependency_count=$2
  shift 2
  export LEAN_PATH="$build/objects:$LEAN_PATH"
  version=$(lean --version)
  [[ $version == *"version 4.33.1,"* ]]
  printf "%s\n" "$version"
  while (( dependency_count>0 )); do
    lean --root="$build/sources" -o "$build/objects/$1.olean" "$build/sources/$1.lean"
    shift
    dependency_count=$((dependency_count-1))
  done
  for module in "$@"; do
    lean -DwarningAsError=true --root="$build/sources" -o "$build/objects/$module.olean" "$build/sources/$module.lean"
    leanchecker --verbose "$module"
    printf "%s leanchecker exit 0\n" "$module"
  done
  lean -DwarningAsError=true --root="$build/sources" "$build/sources/CheckAxioms.lean"
' -- "$build" "${#dependencies[@]}" "${dependencies[@]}" "${modules[@]}"
