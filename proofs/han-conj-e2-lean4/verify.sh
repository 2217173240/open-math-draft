#!/bin/sh
set -eu
HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$HERE"
FORMAL=${FORMAL_CONJECTURES:-$HERE}
if [ "$FORMAL" = "$HERE" ] && [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]; then
  lake exe cache get
fi
mkdir -p verification
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python3 check.py > verification/checks.txt
cmp checks.txt verification/checks.txt
tail -n 7 verification/checks.txt
python3 explore.py > verification/explore.txt
cmp explore.txt verification/explore.txt
(
  cd "$FORMAL"
  lake env lean --version
) > verification/version.txt
grep -F 'Lean (version 4.33.1,' verification/version.txt
if ! (cd "$FORMAL" && lake env lean "$HERE/Solution_Full.lean") > verification/lean.log 2>&1; then
  cat verification/lean.log >&2
  exit 1
fi
cat verification/lean.log
if [ -n "${TECTONIC:-}" ]; then
  TEX=$TECTONIC
else
  TEX=tectonic
fi
"$TEX" --version
export SOURCE_DATE_EPOCH=1798588800
if ! "$TEX" --keep-logs --color never paper/proof_han_E2.tex > verification/tectonic.log 2>&1; then
  cat verification/tectonic.log >&2
  exit 1
fi
cat verification/tectonic.log
python3 audit.py
shasum -a 256 Solution_Full.lean paper/proof_han_E2.tex paper/proof_han_E2.pdf check.py explore.py audit.py verify.sh > verification/SHA256SUMS
cat verification/SHA256SUMS
