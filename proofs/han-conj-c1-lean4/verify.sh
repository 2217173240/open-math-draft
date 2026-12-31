#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
repo="$(cd ../../../.. && pwd)"
formal="${FORMAL_CONJECTURES:-$repo/left-to-solve/open-math-agents/.oma/formal-conjectures}"
export PATH="$PATH:$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/bin/override"
for tool in python3 lake tectonic; do
  command -v "$tool" >/dev/null || { echo "Missing $tool" >&2; exit 1; }
done
if [[ ! -r "$formal/lean-toolchain" ]]; then
  echo "Set FORMAL_CONJECTURES to a prebuilt Lean 4.33.1 Mathlib project." >&2
  exit 1
fi

python3 sanity.py
python3 -c '
import re
from pathlib import Path
src = Path("Solution_Full.lean").read_text(encoding="utf-8")
if re.findall(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)", src) != ["Mathlib"]:
    raise SystemExit("Expected only import Mathlib")
bad = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|partial|sorryAx)\b", src)
if bad:
    raise SystemExit("Prohibited Lean token " + bad.group())
'

version="$(cd "$formal" && lake env lean --version)"
echo "$version"
[[ "$version" == "Lean (version 4.33.1,"* ]] || { echo "Expected Lean 4.33.1" >&2; exit 1; }
mkdir -p "$here/tmp"
scratch="$(mktemp -d "$here/tmp/verify.XXXXXX")"
trap 'rm -f "$scratch/lean.log" "$scratch/tex.log"; rmdir "$scratch"' EXIT
(cd "$formal" && lake env lean "$here/Solution_Full.lean") 2>&1 | tee "$scratch/lean.log"
python3 -c '
from pathlib import Path
import sys
out = Path(sys.argv[1]).read_text(encoding="utf-8")
quote = chr(39)
expected = [quote+"HanC1."+name+quote+" depends on axioms: [propext, Classical.choice, Quot.sound]"
            for name in ("product_converges", "f_spec", "conj_C1")]
if [line.strip() for line in out.splitlines() if line.strip()] != expected:
    raise SystemExit("Unexpected Lean output or axiom report")
' "$scratch/lean.log"

(cd paper && tectonic --keep-logs proof_han_C1.tex) 2>&1 | tee "$scratch/tex.log"
test -s paper/proof_han_C1.pdf
test -s paper/proof_han_C1.log
if grep -Ei 'warning|overfull|underfull|missing character|^!' "$scratch/tex.log" paper/proof_han_C1.log; then
  echo "Tectonic reported a problem" >&2
  exit 1
fi
printf '%s\n' 'PASS. Integer tests, Lean theorem, axiom reports and Tectonic build all verified.'
