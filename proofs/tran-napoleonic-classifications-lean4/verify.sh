#!/usr/bin/env bash
# Rebuild the proof and manuscript with the revisions pinned in this package.
set -euo pipefail
cd "$(dirname "$0")"
here=$(pwd -P)
project="${FORMAL_CONJECTURES:-${FORMAL_CONJECTURES_DIR:-$here}}"
tex="${TECTONIC:-tectonic}"
export SOURCE_DATE_EPOCH=1798588800
unset PYTHONOPTIMIZE
export LEAN_NUM_THREADS=1
mkdir -p verification
if [[ "$project" = "$here" && ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]]; then
  lake exe cache get
fi
python3 -B audit.py source
(cd "$project" && lake env lean --version) >verification/version.txt
grep -F 'Lean (version 4.33.1,' verification/version.txt
if ! (cd "$project" && lake env lean -DwarningAsError=true "$here/Solution_Full.lean" -j1) >verification/lean.log 2>&1; then
  cat verification/lean.log >&2
  exit 1
fi
cat verification/lean.log
diff -u verification/expected-axioms.txt verification/lean.log
python3 -IB verification/check_geometry.py >verification/test-replay.log
cmp verification/numerical.log verification/test-replay.log
tail -n 1 verification/test-replay.log
python3 -IB verification/root_scan.py >verification/root-replay.log
cmp verification/root_scan.log verification/root-replay.log
head -n 1 verification/root-replay.log

(
  cd paper
  "$tex" --version
  "$tex" --color never --keep-logs main.tex
) 2>&1 | tee verification/tectonic.log
python3 -B audit.py result
shasum -a 256 Solution_Full.lean paper/main.tex paper/main.pdf \
  audit.py verify.sh verification/check_geometry.py verification/numerical.log verification/root_scan.py verification/root_scan.log lean-toolchain lakefile.toml verification/expected-axioms.txt >verification/SHA256SUMS
shasum -a 256 -c verification/SHA256SUMS
