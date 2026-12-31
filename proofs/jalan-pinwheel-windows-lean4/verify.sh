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
if ! (cd "$project" && lake env lean "$here/Solution_Full.lean") >verification/lean.log 2>&1; then
  cat verification/lean.log >&2
  exit 1
fi
cat verification/lean.log
diff -u verification/expected-axioms.txt verification/lean.log
python3 -B evaluate.py --check >verification/test-replay.log
cmp verification/numerical.log verification/test-replay.log
tail -n 3 verification/test-replay.log
python3 -B check_scale.py >verification/scale-replay.log
cmp verification/scale-check.log verification/scale-replay.log
builddir=$(mktemp -d)
trap 'rm -f "$builddir/residues"; rmdir "$builddir"' EXIT
"${CXX:-c++}" -std=c++17 -O2 residues.cpp -o "$builddir/residues"
"$builddir/residues" >verification/residues-replay.log
cmp residues.log verification/residues-replay.log
(
  cd paper
  "$tex" --version
  "$tex" --color never --keep-logs windows.tex
) 2>&1 | tee verification/tectonic.log
python3 -B audit.py result
shasum -a 256 Solution_Full.lean paper/windows.tex paper/windows.pdf \
  audit.py verify.sh evaluate.py verification/numerical.log LICENSE-AFTD check_scale.py verification/scale-check.log residues.cpp residues.log lean-toolchain lakefile.toml verification/expected-axioms.txt >verification/SHA256SUMS
shasum -a 256 -c verification/SHA256SUMS
