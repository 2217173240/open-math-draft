#!/bin/sh
# Run from any directory. LEAN_PROJECT may point to another prebuilt Mathlib checkout.
set -eu
cd "$(dirname "$0")"
base=$(pwd)
project=${LEAN_PROJECT:-"$base/../../../../left-to-solve/open-math-agents/.oma/formal-conjectures"}

python3 -E check.py > check.log
cat check.log

for src in Solution.lean Solution_Full.lean; do
  test -s "$src"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide|axiom|unsafe|partial|implemented_by|extern)([^[:alnum:]_]|$)' "$src"; then
    echo "Forbidden token in $src" >&2
    exit 1
  fi
  awk '/^import / && $2 !~ /^Mathlib(\.|$)/ {print "Unexpected import: " $0; exit 1}' "$src"
done

verify_lean_file() {
  file=$1
  log=$2
  shift 2
  result=0
  (cd "$project" && lake env lean --version && lake env lean "$base/$file") > "$log" 2>&1 || result=$?
  printf '%s exit code %s\n' "$file" "$result" >> "$log"
  cat "$log"
  [ "$result" -eq 0 ] || exit "$result"
  if grep -Eiq 'warning:|error:|sorryAx' "$log"; then exit 1; fi
  if [ "$(grep -c 'depends on axioms:' "$log")" -ne "$#" ]; then
    echo "Unexpected axiom report count for $file" >&2
    exit 1
  fi
  for name in "$@"; do
    grep -Fxq "'ShahKiselev.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log" || {
      echo "Missing or unexpected axiom list for $name" >&2
      exit 1
    }
  done
  printf 'Verified all %d axiom lists in %s.\n' "$#" "$file"
}

set -- mem_Phi_iff claim_5_4 B_constant B_predict B_pin predict_numerator ConjPredictCp EqPredictValue
verify_lean_file Solution.lean lean.log "$@"
verify_lean_file Solution_Full.lean lean_full.log "$@" \
  operator_identity multiplier_unique wronskian_powers cNat_pos cInt_pos \
  operator_cut operator_numerator numerator_integral W_dvd_numerator operator_claim_5_4 \
  cInt_cast primary_identity int_multiplier_iff positive_multiplier_unique \
  ConjPredictCp_primary_int W_dvd_pinned_numerator ConjPredictCp_of_multiplier ConjPredictCp_operator
printf '%s\n' 'All numerical, source and Lean checks passed.'
