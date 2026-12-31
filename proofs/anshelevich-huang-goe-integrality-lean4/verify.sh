#!/usr/bin/env bash
# Rebuild the proof and check all finite certificates with no network data inputs.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"
mathlib="${MATHLIB_DIR:-$root/../../../../left-to-solve/open-math-agents/.oma/formal-conjectures}"
texbin="${TECTONIC:-$(command -v tectonic || true)}"
if [[ -z "$texbin" ]]; then
  for candidate in "$root/.tools/tectonic" "$root/../c24_chebotarev_harm/.tools/tectonic" "$root/../c21_han_M3/.tools/tectonic"; do
    if [[ -x "$candidate" ]]; then texbin="$candidate"; break; fi
  done
fi
if [[ -z "$texbin" || ! -x "$texbin" ]]; then
  echo 'Set TECTONIC to an executable path, or add tectonic to PATH.' >&2
  exit 1
fi
texbin="$(cd "$(dirname "$texbin")" && pwd)/$(basename "$texbin")"
if [[ ! -d "$mathlib" ]]; then
  echo 'Set MATHLIB_DIR to the prebuilt Lean 4.33.1 Mathlib project.' >&2
  exit 1
fi

mkdir -p verification
python3 -c '
import pathlib, re
s = pathlib.Path("Solution_Full.lean").read_text()
if re.findall(r"^\s*import\s+(.+)$", s, re.M) != ["Mathlib"]:
    raise SystemExit("Expected only import Mathlib")
bad = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|partial|sorryAx)\b", s)
if bad:
    raise SystemExit("Forbidden Lean token " + bad.group())
'

echo "Checking Lean and all printed dependencies"
(
  cd "$mathlib"
  lake env lean --version
  lake env lean -DwarningAsError=true "$root/Solution_Full.lean"
) 2>&1 | tee verification/lean.txt
python3 -c '
from pathlib import Path
import re
log = Path("verification/lean.txt").read_text()
if "Lean (version 4.33.1," not in log:
    raise SystemExit("Unexpected Lean version")
names = re.findall(r"^#print axioms (\S+)$", Path("Solution_Full.lean").read_text(), re.M)
required = {"goe_integrality", "JackExtreme.goe_integrality", "jack_extreme_exists",
            "jack_row", "triangular", "colored_integrality", "insertion_step"}
if not required.issubset(names):
    raise SystemExit("Missing dependency check")
lines = [row for row in log.splitlines() if "depends on axioms" in row]
expect = [repr("GOE." + name) + " depends on axioms: [propext, Classical.choice, Quot.sound]"
          for name in names]
if lines != expect or re.search(r"warning:|error:|sorryAx", log, re.I):
    raise SystemExit("Unexpected Lean diagnostics or dependencies")
'

echo "Checking decorated permutations, recurrence, both transforms and inversion"
python3 triangle.py > verification/triangle.txt
cmp triangle.txt verification/triangle.txt
grep -E 'enumerated independently|1830 entries' verification/triangle.txt

echo "Checking all Jack pairs through degree 12 for every positive second parameter"
python3 check_ghc.py 1 2 3 4 5 6 7 8 9 10 11 12 | tee verification/ghc.txt
grep -q '^n=12: 77 partitions, 71148 coefficients, 22958 nonzero' verification/ghc.txt

echo "Compiling the paper"
(cd paper && "$texbin" --keep-logs proof_goe_integrality.tex) 2>&1 | tee verification/tectonic.txt
test -s paper/proof_goe_integrality.pdf
test -s paper/proof_goe_integrality.log
if grep -Ei 'warning|error:|overfull|underfull|missing character|undefined references' \
    verification/tectonic.txt paper/proof_goe_integrality.log; then
  echo 'Typesetting diagnostic found.' >&2
  exit 1
fi
echo "All checks passed."
