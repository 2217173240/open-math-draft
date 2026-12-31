#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export SOURCE_DATE_EPOCH=1798588800
if [ -z "${LEAN_PROJECT:-}" ] && [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]; then
  lake exe cache get
fi
python3 -B verify.py
shasum -a 256 Solution_Full.lean modules/*.lean *.py verify.sh paper/*.pdf paper/*.tex lean-toolchain lakefile.toml > verification/SHA256SUMS
shasum -a 256 -c verification/SHA256SUMS
