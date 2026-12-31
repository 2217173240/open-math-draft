#!/usr/bin/env bash
# Run the standalone Lean proof, independent arithmetic checks and Tectonic build.
set -euo pipefail
cd "$(dirname "$0")"
here=$(pwd -P)
project="${FORMAL_CONJECTURES:-${FORMAL_CONJECTURES_DIR:-$here}}"
if [ "$project" = "$here" ] && [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]; then
  lake exe cache get
fi
project=$(cd "$project" && pwd -P)
proof="$here/Solution_Full.lean"
tex=${TECTONIC:-$(command -v tectonic || true)}
if [[ ! -x "$tex" ]]; then
  echo 'Install Tectonic or set TECTONIC to its executable path.' >&2
  exit 1
fi
mkdir -p verification
if grep -nEw 'sorry|admit|axiom|native_decide|unsafe|partial|opaque|extern' "$proof"; then
  echo 'A prohibited Lean token was found.' >&2
  exit 1
fi
theorems=(product_converges allowed_iff han_A3)
diff -u <(printf '%s\n' "${theorems[@]}") <(awk '/^(theorem|lemma) / {print $2}' "$proof")
diff -u <(printf '%s\n' "${theorems[@]}") <(awk '/^#print axioms / {print $3}' "$proof")
(cd "$project" && lake env lean --version) | tee verification/toolchain.log
grep -Fq 'Lean (version 4.33.1,' verification/toolchain.log
(cd "$project" && lake env lean "$proof") 2>&1 | tee verification/lean.log
diff -u <(printf "'HanA3.%s' depends on axioms: [propext, Classical.choice, Quot.sound]\n" "${theorems[@]}") verification/lean.log
printf 'Standalone proof and public dependencies verified.\n'
PYTHONOPTIMIZE=0 python3 -B experiment.py | tee verification/experiment.log
"$tex" --version | tee -a verification/toolchain.log
export SOURCE_DATE_EPOCH=1798588800
"$tex" --color never --keep-logs paper/proof_han_A3.tex 2>&1 | tee verification/tectonic.log
test -s paper/proof_han_A3.pdf
test -s paper/proof_han_A3.log
mv paper/proof_han_A3.log verification/tex.log
if grep -Ein 'warning|overfull|underfull|error:' verification/tectonic.log verification/tex.log; then
  echo 'TeX diagnostics found.' >&2
  exit 1
fi
if command -v pdfinfo >/dev/null 2>&1; then
  pdfinfo paper/proof_han_A3.pdf > verification/pdfinfo.log
fi
shasum -a 256 Solution_Full.lean probe.py forms.py cert.py experiment.py verify.sh \
  paper/proof_han_A3.tex paper/proof_han_A3.pdf > verification/SHA256SUMS
printf 'Verified Han A3 for all orders. The PDF build produced no warnings.\n'
