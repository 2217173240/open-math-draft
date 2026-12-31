#!/usr/bin/env bash
# Run from any directory, using the pinned Lean and Mathlib environment.
set -euo pipefail
cd "$(dirname "$0")"
here=$(pwd -P)
project="${FORMAL_CONJECTURES:-$here}"
tex="${TECTONIC:-tectonic}"
unset PYTHONOPTIMIZE
export SOURCE_DATE_EPOCH=1798588800
mkdir -p verification
if [[ "$project" = "$here" && ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Ring/Basic.olean ]]; then
  lake exe cache get
fi
(cd "$project" && lake env lean --version) > verification/version.txt
grep -F 'Lean (version 4.33.1,' verification/version.txt
if ! (cd "$project" && lake env lean "$here/Solution_Full.lean") > verification/lean.log 2>&1; then
  cat verification/lean.log >&2
  exit 1
fi
diff -u verification/expected-axioms.txt verification/lean.log
cat verification/version.txt verification/lean.log > lean.log
python3 -B check.py | tee verification/words.log
(
  cd paper
  "$tex" --version
  "$tex" --keep-logs --color never main.tex
  test -s main.log && test -s main.pdf
) 2>&1 | tee verification/tectonic.log
if grep -Ein 'warning:|overfull|underfull|missing character|^!|undefined reference' paper/main.log verification/tectonic.log; then
  echo 'TeX reported a diagnostic' >&2
  exit 1
fi
grep -E '\(1 page,' paper/main.log
shasum -a 256 Solution_Full.lean check.py verify.sh lean-toolchain lakefile.toml \
  verification/expected-axioms.txt paper/main.tex paper/main.pdf > verification/SHA256SUMS
shasum -a 256 -c verification/SHA256SUMS
