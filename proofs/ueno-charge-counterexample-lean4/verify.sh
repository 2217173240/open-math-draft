#!/usr/bin/env bash
# Recreate the labelled class and both certificates, then check the Lean proof.
set -euo pipefail
cd "$(dirname "$0")"
here=$(pwd -P)
project="${FORMAL_CONJECTURES:-$here}"
export SOURCE_DATE_EPOCH=1798588800
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
mkdir -p verification
if [[ "$project" = "$here" && ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Set/Card.olean ]]; then
  lake exe cache get
fi
python3 -B witness.py | tee verification/witness.log
python3 -B generate.py --check
python3 -B paper/data.py --check
python3 -B paper/check_certificate.py | tee verification/certificate.log
export LEAN_NUM_THREADS=1
(cd "$project" && lake env lean --version) > verification/version.txt
grep -F 'Lean (version 4.33.1,' verification/version.txt
if ! (cd "$project" && lake env lean "$here/Solution_Full.lean") > verification/lean.log 2>&1; then
  cat verification/lean.log >&2
  exit 1
fi
diff -u verification/expected-axioms.txt verification/lean.log
cat verification/lean.log
./paper/build.sh
shasum -a 256 Solution_Full.lean generate.py witness.py explore.cpp verify.sh lean-toolchain lakefile.toml \
  prior/witness67.txt prior/Righi-LICENSE src/*.lean.in verification/expected-axioms.txt \
  paper/build.sh paper/article.in paper/check_certificate.py paper/data.py paper/charge.tex paper/charge.pdf > verification/SHA256SUMS
shasum -a 256 -c verification/SHA256SUMS
