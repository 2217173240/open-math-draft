#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 SOURCE_DATE_EPOCH=1798588800
unset PYTHONOPTIMIZE
root=$(pwd -P)
project="${FORMAL_CONJECTURES:-${FORMAL_CONJECTURES_DIR:-$root}}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
shasum -a 256 -c supplement/SHA256SUMS
python3 -IB audit.py source
if [[ "$project" = "$root" && ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]]; then
  lake exe cache get
fi
( cd "$project" && lake env lean --version ) | grep -F 'Lean (version 4.33.1,'
{ cat Solution_Full.lean; printf '\n'; cat supplement/Supplement.lean; } >"$tmp/Combined.lean"
if ! (cd "$project" && lake env lean -DwarningAsError=true "$tmp/Combined.lean" -j1) >"$tmp/combined.log" 2>&1; then
  tail -35 "$tmp/combined.log" >&2
  exit 1
fi
cmp "$tmp/combined.log" supplement/expected.txt
head -112 "$tmp/combined.log" | cmp - verification/expected-axioms.txt
test "$(wc -l < "$tmp/combined.log")" -eq 128
for f in countercheck independent; do
  python3 -IB "supplement/$f.py" > "$tmp/$f.log"
  cmp "$tmp/$f.log" "supplement/$f.log"
done
cp supplement/source_supplement.tex "$tmp/"
(cd "$tmp" && "${TECTONIC:-tectonic}" --color never --keep-logs source_supplement.tex) >"$tmp/build.log" 2>&1
if grep -Ei 'warning:|warning \(|^underfull|^overfull|^!|^error:|missing character' "$tmp"/{source_supplement,build}.log; then
  exit 1
fi
grep -F '(2 pages,' "$tmp/source_supplement.log"
test -s "$tmp/source_supplement.pdf"
printf '%s\n' '128 ordered reports, including all 112 base results, and both arithmetic controls matched.'
