#!/usr/bin/env bash
# Recheck the theorem, its dependency list and the independent arithmetic tests.
# Add --paper to rebuild the TeX document and check the final log as well.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
proof="$here/Solution_Full.lean"
project="${FORMAL_CONJECTURES_DIR:-$here/../../../../left-to-solve/open-math-agents/.oma/formal-conjectures}"
if [[ $# -gt 1 || ( $# -gt 0 && "$1" != "--paper" ) ]]; then
    echo 'Usage: ./verify.sh [--paper]' >&2
    exit 2
fi
[[ -r "$proof" && -r "$project/lean-toolchain" ]] || {
    echo 'Missing proof or Lake project. Check FORMAL_CONJECTURES_DIR.' >&2
    exit 1
}
python3 -B -c '
import pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
bad = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|partial|opaque|extern|sorryAx)\b")
for line, content in enumerate(text.splitlines(), 1):
    if bad.search(content):
        sys.exit(f"Rejected Lean source on line {line}: {content}")
print("Lean source scan passed.")
' "$proof"
(
    cd -- "$project"
    version="$(lake env lean --version)"
    printf '%s\n' "$version"
    [[ "$version" == "Lean (version 4.33.1,"* ]] || {
        echo 'Expected Lean 4.33.1.' >&2
        exit 1
    }
    if ! output="$(lake env lean "$proof" 2>&1)"; then
        printf '%s\n' "$output" >&2
        exit 1
    fi
    printf '%s\n' "$output"
    expected="'HanA4.han_A4' depends on axioms: [propext, Classical.choice, Quot.sound]"
    [[ "$output" == "$expected" ]] || {
        echo 'Unexpected compiler output or theorem dependencies.' >&2
        exit 1
    }
)
python3 -B "$here/sanity.py"
if [[ "${1:-}" == "--paper" ]]; then
    export PATH="$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/bin/override:$PATH"
    cd -- "$here/paper"
    if ! result="$(tectonic --keep-logs proof_han_A4.tex 2>&1)"; then
        printf '%s\n' "$result" >&2
        exit 1
    fi
    printf '%s\n' "$result"
    [[ -s proof_han_A4.pdf && -s proof_han_A4.log ]]
    if printf '%s\n' "$result" | grep -Ei 'warning:|error:' ||
       grep -Ei '(^!|warning:|warning on input line|^overfull|^underfull|missing character:)' proof_han_A4.log; then
        echo 'TeX reported a warning or layout problem.' >&2
        exit 1
    fi
fi
echo 'All requested checks passed.'
