#!/bin/sh
# Recheck the standalone theorem, its trust base, the six examples and the PDF.
set -eu
cd "$(dirname "$0")"
base=$(pwd -P)
project=${FORMAL_CONJECTURES:-"$base/../../../../left-to-solve/open-math-agents/.oma/formal-conjectures"}
if [ ! -d "$project" ]; then
    echo "Set FORMAL_CONJECTURES to a Lean 4.33.1 project with prebuilt Mathlib." >&2
    exit 1
fi
if [ -n "${TECTONIC:-}" ]; then
    tex=$TECTONIC
elif command -v tectonic >/dev/null 2>&1; then
    tex=tectonic
elif [ -x .tools/tectonic ]; then
    tex="$base/.tools/tectonic"
else
    echo "Install Tectonic or set TECTONIC to its executable." >&2
    exit 1
fi

shasum -a 256 -c sources.sha256
python3 -I endpoint.py
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|sorryAx)([^[:alnum:]_]|$)' Solution_Full.lean; then
    echo "Forbidden declaration or proof shortcut" >&2
    exit 1
fi
[ "$(grep -E '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]' Solution_Full.lean)" = 'import Mathlib' ]
[ "$(grep -c '^#print axioms ' Solution_Full.lean)" -eq 2 ]

version=$(cd "$project" && lake env lean --version)
printf '%s\n' "$version" > lean.log
case "$version" in
    'Lean (version 4.33.1,'*) ;;
    *) cat lean.log >&2; echo "Lean 4.33.1 is required." >&2; exit 1 ;;
esac
if ! (cd "$project" && lake env lean "$base/Solution_Full.lean") >> lean.log 2>&1; then
    cat lean.log >&2
    exit 1
fi
cat lean.log
if grep -Eiq 'warning:|error:|sorryAx' lean.log; then exit 1; fi
[ "$(grep -c 'depends on axioms:' lean.log)" -eq 2 ]
for name in c_harm_full c_harm; do
    grep -Fxq "'Chebotarev.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" lean.log || {
        echo "Unexpected axiom report for $name" >&2
        exit 1
    }
done

paper=paper/proof_chebotarev_harm
"$tex" --version
if ! "$tex" --keep-logs "$paper.tex" > paper/build.log 2>&1; then
    cat paper/build.log >&2
    exit 1
fi
cat paper/build.log
test -s "$paper.pdf" && test -s "$paper.log" || exit 1
if grep -Ein 'warning:|error:|overfull|underfull|undefined references|missing character|^!' \
        "$paper.log" paper/build.log; then
    echo "TeX diagnostic found" >&2
    exit 1
fi
grep -Eq 'Output written on .*\(5 pages,' "$paper.log"
printf '%s\n' 'Verified both theorems, all six endpoint checks and the five-page PDF.'
