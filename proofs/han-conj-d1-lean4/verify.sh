#!/bin/sh
set -eu
HERE=$(CDPATH= cd -- "$(dirname "$0")" && pwd -P)
cd "$HERE"
PROJECT="${FORMAL_CONJECTURES:-${FORMAL_CONJECTURES_DIR:-$HERE}}"
if [ "$PROJECT" = "$HERE" ] && [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]; then
  lake exe cache get
fi
mkdir -p verification
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python3 explore.py > verification/explore.txt
python3 check.py > verification/checks.txt
cat verification/checks.txt
(cd "$PROJECT" && lake env lean --version) > verification/version.txt
grep -F 'Lean (version 4.33.1,' verification/version.txt
if ! (cd "$PROJECT" && lake env lean "$HERE/Solution_Full.lean") > verification/lean.log 2>&1; then
  cat verification/lean.log >&2
  exit 1
fi
cat verification/lean.log
if [ -n "${TECTONIC:-}" ]; then
  TEX=$TECTONIC
elif [ "$(uname -s)-$(uname -m)" = Darwin-arm64 ] && [ -x .tools/tectonic ]; then
  TEX="$HERE/.tools/tectonic"
else
  TEX=tectonic
fi
"$TEX" --version
export SOURCE_DATE_EPOCH=1798588800
if ! "$TEX" --keep-logs --color never paper/proof_han_D1.tex > verification/tectonic.log 2>&1; then
  cat verification/tectonic.log >&2
  exit 1
fi
cat verification/tectonic.log
python3 audit.py
shasum -a 256 Solution_Full.lean paper/proof_han_D1.tex paper/proof_han_D1.pdf \
  check.py explore.py audit.py verify.sh > verification/SHA256SUMS
cat verification/SHA256SUMS
