#!/usr/bin/env bash
# Verify the unbounded theorem, repeat the independent checks and rebuild the paper.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
cd "$here"
project="${FORMAL_CONJECTURES:-${FORMAL_CONJECTURES_DIR:-$here}}"
if [ "$project" = "$here" ] && [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]; then
  lake exe cache get
fi
project=$(cd "$project" && pwd -P)
tectonic_bin=${TECTONIC:-}
if [[ -z "$tectonic_bin" ]]; then
  if command -v tectonic >/dev/null 2>&1; then
    tectonic_bin=$(command -v tectonic)
  elif [[ -x "$here/.tools/tectonic" ]]; then
    tectonic_bin="$here/.tools/tectonic"
  else
    echo 'Set TECTONIC to an executable or install Tectonic on PATH.' >&2
    exit 1
  fi
fi
mkdir -p verification
proof="$here/Solution_Full.lean"
if grep -nEw 'sorry|admit|axiom|native_decide|unsafe|partial|opaque|extern' "$proof"; then
  echo 'Forbidden Lean tokens found.' >&2
  exit 1
fi
public=(product_converges shifted allowed_iff han_C2)
diff -u <(printf '%s\n' "${public[@]}") <(awk '/^(theorem|lemma) / {print $2}' "$proof")
diff -u <(printf '%s\n' "${public[@]}") <(awk '/^#print axioms / {print $3}' "$proof")
echo 'Lean source audit passed.'
(cd "$project" && lake env lean --version) | tee verification/toolchain.log
grep -Fq 'Lean (version 4.33.1,' verification/toolchain.log
(cd "$project" && lake env lean "$proof") 2>&1 | tee verification/lean.log
diff -u <(printf "'HanC2.%s' depends on axioms: [propext, Classical.choice, Quot.sound]\n" "${public[@]}") verification/lean.log
echo 'All four public theorems use only the three standard dependencies.'
PYTHONOPTIMIZE=0 python3 states.py | tee verification/states.log
PYTHONOPTIMIZE=0 python3 experiment.py | tee verification/experiment.log
"$tectonic_bin" --version | tee -a verification/toolchain.log
export SOURCE_DATE_EPOCH=1798588800
"$tectonic_bin" --color never --keep-logs paper/proof_han_C2.tex 2>&1 | tee verification/tectonic.log
test -s paper/proof_han_C2.pdf
test -s paper/proof_han_C2.log
mv paper/proof_han_C2.log verification/tex.log
if grep -Ein 'warning|overfull|underfull|error:' verification/tectonic.log verification/tex.log; then
  echo 'TeX diagnostics found.' >&2
  exit 1
fi
shasum -a 256 Solution_Full.lean states.py experiment.py verify.sh paper/proof_han_C2.tex paper/proof_han_C2.pdf > verification/SHA256SUMS
echo 'PASS. Han C2, exact arithmetic checks and warning-free PDF verified.'
