#!/usr/bin/env bash
# Run from anywhere. All generated verification files stay beside this script.
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
formal="${FORMAL_CONJECTURES_DIR:-$root/../../../../left-to-solve/open-math-agents/.oma/formal-conjectures}"
export TMPDIR="$root/.tmp" SOURCE_DATE_EPOCH=1798588800
mkdir -p "$TMPDIR/paper" logs
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 exact_check.py | tee logs/exact.log

# The checkout is used solely to select its existing Lean environment.
(
  cd "$formal"
  lake env lean --version
) | tee logs/lean_version.log
grep -Fq 'Lean (version 4.33.1,' logs/lean_version.log
(
  cd "$formal"
  lake env lean "$root/Solution_Full.lean"
) 2>&1 | tee logs/lean.log

python3 -c '
from pathlib import Path
import re
src = Path("Solution_Full.lean").read_text()
forbidden = re.findall(r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|opaque|extern)\b",src)
if forbidden:
    raise SystemExit(f"Forbidden Lean tokens: {forbidden}")
names = ["counterexample_values", "not_D1gen4"]
if re.findall(r"^(?:theorem|lemma)\s+(\w+)", src, re.M) != names:
    raise SystemExit("Public declaration list changed")
if re.findall(r"^#print axioms (\w+)", src, re.M) != names:
    raise SystemExit("Incomplete theorem audit")
expected = [repr("PrabhaPattekar."+n)+" depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
if Path("logs/lean.log").read_text().strip().splitlines() != expected:
    raise SystemExit("Unexpected Lean output or axiom dependency")
'
if [[ -n "${TECTONIC:-}" ]]; then
  tex="$TECTONIC"
elif [[ -x "$root/.tools/tectonic" ]]; then
  tex="$root/.tools/tectonic"
elif command -v tectonic >/dev/null 2>&1; then
  tex="$(command -v tectonic)"
elif [[ "$(uname -s)-$(uname -m)" == "Darwin-arm64" ]]; then
  mkdir -p "$root/.tools"
  archive="$TMPDIR/tectonic.tar.gz"
  url='https://github.com/tectonic-typesetting/tectonic/releases/download/tectonic%400.17.0/tectonic-0.17.0-aarch64-apple-darwin.tar.gz'
  curl -fLsS --retry 2 "$url" -o "$archive"
  printf '%s  %s\n' a3f1cac7c5678f01661a92212f58480ae3b0634115d880dbc59e2953ded45667 "$archive" | shasum -a 256 -c -
  tar -xzf "$archive" -C "$root/.tools" tectonic
  tex="$root/.tools/tectonic"
else
  echo 'Set TECTONIC to a local Tectonic executable.' >&2
  exit 1
fi
name=proof_prabha_pattekar_D1
"$tex" --version | tee logs/tectonic_version.log
options=(--keep-logs --color never --outdir "$TMPDIR/paper")
if [[ "${TECTONIC_FETCH:-0}" == 0 ]]; then options+=(--only-cached); fi
"$tex" "${options[@]}" "paper/$name.tex" 2>&1 | tee logs/tectonic.log
if grep -Ei '(^|[[:space:]])warning([[:space:]]|:|$)|overfull|underfull|^error:|^!' logs/tectonic.log "$TMPDIR/paper/$name.log"; then
  echo 'TeX diagnostics detected.' >&2
  exit 1
fi
grep -Eq '[(]2 pages,' "$TMPDIR/paper/$name.log"
test -s "$TMPDIR/paper/$name.pdf"
cp "$TMPDIR/paper/$name.pdf" "paper/$name.pdf"
shasum -a 256 Solution_Full.lean exact_check.py "paper/$name.tex" "paper/$name.pdf" | tee logs/SHA256SUMS
printf '%s\n' 'PASS — D1^gen(4) disproved, Lean and TeX clean.'
