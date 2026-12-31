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
digest=$(python3 -B controls.py)
(cd "$project" && lake env lean --version) >verification/version.txt
grep -F 'Lean (version 4.33.1,' verification/version.txt
if ! (cd "$project" && lake env lean -DwarningAsError=true "$here/Solution_Full.lean") >verification/lean.log 2>&1; then
  cat verification/lean.log >&2
  exit 1
fi
cat verification/lean.log
diff -u verification/expected-axioms.txt verification/lean.log
python3 -B controls.py verification/lean.log "$digest" >verification/controls-replay.log
cmp verification/controls.log verification/controls-replay.log
python3 -B crosscheck.py >verification/test-replay.log
cmp verification/numerical.log verification/test-replay.log
tail -n 3 verification/test-replay.log
python3 -B paper/check.py > verification/paper-replay.log
cmp verification/paper-counts.log verification/paper-replay.log
python3 -IB verification/orthogonal.py >verification/orthogonal-replay.log
cmp verification/orthogonal.log verification/orthogonal-replay.log
head -n 3 verification/orthogonal-replay.log
(
  cd paper
  "$tex" --version
  "$tex" --color never --keep-logs okada.tex
) 2>&1 | tee verification/tectonic.log
python3 -B audit.py result
shasum -a 256 Solution_Full.lean paper/okada.tex paper/okada.pdf \
  audit.py verify.sh controls.py verification/controls.log crosscheck.py verification/numerical.log counts.py independent.py cert.json moments40.json signs40.log paper/check.py verification/paper-counts.log verification/orthogonal.py verification/orthogonal.log verification/independent.log lean-toolchain lakefile.toml verification/expected-axioms.txt >verification/SHA256SUMS
shasum -a 256 -c verification/SHA256SUMS
