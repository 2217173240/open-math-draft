#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798588800
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
mkdir -p ../verification
python3 -B data.py --check
tex="${TECTONIC:-tectonic}"
(
  "$tex" --version
  "$tex" --color never --keep-logs charge.tex
) 2>&1 | tee ../verification/tectonic.log
test -s charge.log && test -s charge.pdf
if grep -Ein 'warning:|overfull|underfull|missing character|^!|undefined reference' charge.log ../verification/tectonic.log; then
  echo 'TeX reported a diagnostic' >&2
  exit 1
fi
grep -E '\(4 pages,' charge.log
