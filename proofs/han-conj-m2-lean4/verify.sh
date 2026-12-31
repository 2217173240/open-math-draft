#!/usr/bin/env bash
# Read the prebuilt Lean project without generating build products there.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd -P)"
cd "$here"
project="${LEAN_PROJECT:-$here/../../../../left-to-solve/open-math-agents/.oma/formal-conjectures}"
source_file="$here/Solution_Full.lean"
if [[ -n "${TECTONIC:-}" ]]; then
  tex="$TECTONIC"
elif command -v tectonic >/dev/null 2>&1; then
  tex="$(command -v tectonic)"
else
  tex="$here/.tools/tectonic"
fi
if [[ ! -d "$project" ]]; then
  printf 'Set LEAN_PROJECT to a Lean 4.33.1 project with prebuilt Mathlib.\n' >&2
  exit 1
fi
if [[ ! -x "$tex" ]]; then
  printf 'Install tectonic or set TECTONIC to the executable path.\n' >&2
  exit 1
fi
log="$(mktemp "$here/.lean-check.XXXXXX")"
trap 'rm -f "$log"' EXIT
unset PYTHONOPTIMIZE

python3 - "$source_file" <<'PY'
from pathlib import Path
import re, sys
source = Path(sys.argv[1]).read_text(encoding='utf-8')
imports = re.findall(r'^\s*(?:public\s+)?import\s+(.+)$', source, re.M)
if imports != ['Mathlib']:
    raise SystemExit(f'Unexpected Lean imports {imports!r}')
forbidden = re.findall(r'\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b', source)
if forbidden:
    raise SystemExit(f'Forbidden declaration or tactic {forbidden!r}')
print('Standalone Lean source check passed.')
PY
python3 certificate.py
python3 paper/check.py
(
  cd "$project"
  version="$(lake env lean --version)"
  printf '%s\n' "$version"
  [[ "$version" == "Lean (version 4.33.1,"* ]] || exit 1
  lake env lean "$source_file"
) 2>&1 | tee "$log"
python3 - "$log" <<'PY'
from pathlib import Path
import sys
output = Path(sys.argv[1]).read_text(encoding='utf-8')
reports = [line for line in output.splitlines() if 'depends on axioms' in line]
expected = [f"'HanM2.han_M2_{i}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for i in ('three', 'seven')]
if reports != expected or 'warning:' in output or 'error:' in output:
    raise SystemExit('Lean diagnostics or unexpected axiom reports.')
print('Both statements passed the Lean kernel and axiom checks.')
PY
(
  cd "$here/paper"
  "$tex" --version
  "$tex" --keep-logs proof_han_M2.tex
  test -s proof_han_M2.pdf
  test -s proof_han_M2.log
  if grep -Ein 'overfull|underfull|warning|undefined (references|control)|^!' proof_han_M2.log; then
    printf 'Review TeX diagnostics.\n' >&2
    exit 1
  fi
)
printf 'Verification passed.\n'
