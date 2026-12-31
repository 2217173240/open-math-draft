#!/usr/bin/env bash
set -euo pipefail

work="$(cd "$(dirname "$0")" && pwd)"
project="$work/../../../../left-to-solve/open-math-agents/.oma/formal-conjectures"
export PATH="$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/bin/override:$PATH"
cd "$work"
mkdir -p logs
src="$work/Solution_Full.lean"

python3 -B -c '
from pathlib import Path
import re
source = Path("Solution_Full.lean").read_text(encoding="utf-8")
pattern = r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|partial|opaque|extern)\b"
matches = [(n, match.group()) for n, line in enumerate(source.splitlines(), 1)
           for match in re.finditer(pattern, line)]
if matches:
    raise SystemExit(f"Forbidden Lean tokens at {matches!r}")
public = re.findall(r"^theorem\s+(\w+)\b", source, re.M)
printed = re.findall(r"^#print axioms HanA1\.(\w+)$", source, re.M)
expected = ["coeff_G_product", "mahler_coeff", "hankel_odd_part",
            "han_conjecture_A1", "hankel_stability"]
if public != expected or printed != expected:
    raise SystemExit(f"Public theorems or reports differ: {public!r}, {printed!r}")
print(f"PASS: forbidden-token scan and {len(public)} public theorem reports.")
' | tee logs/scan.log

(
  cd "$project"
  lake env lean --version
  git -C .lake/packages/mathlib rev-parse HEAD
) | tee logs/environment.log
grep -q 'Lean (version 4\.33\.1,' logs/environment.log
(
  cd "$project"
  lake env lean "$src"
) 2>&1 | tee logs/lean.log

python3 -B -c '
from pathlib import Path
import re
source = Path("Solution_Full.lean").read_text(encoding="utf-8")
names = re.findall(r"^#print axioms (.+)$", source, re.M)
observed = Path("logs/lean.log").read_text(encoding="utf-8").splitlines()
expected = [f"{name!r} depends on axioms: [propext, Classical.choice, Quot.sound]"
            for name in names]
if observed != expected:
    raise SystemExit("Unexpected Lean diagnostics or dependency set")
print("PASS: Lean compiled without warnings. All five dependency sets match.")
'
python3 -B sanity.py | tee logs/sanity.log

(
  cd paper
  tectonic --keep-logs proof_han_A1.tex
) 2>&1 | tee logs/tectonic.log
if grep -Ein 'warning|overfull|underfull|missing character|latex error' \
    logs/tectonic.log paper/proof_han_A1.log; then
  echo "Unexpected TeX diagnostics." >&2
  exit 1
fi
test -s paper/proof_han_A1.pdf
pdfinfo paper/proof_han_A1.pdf > logs/pdfinfo.log
grep -E '^(Pages|Page size|File size)' logs/pdfinfo.log
echo 'PASS: Tectonic compiled the paper without warnings.'
echo 'PASS: all checks completed.'
