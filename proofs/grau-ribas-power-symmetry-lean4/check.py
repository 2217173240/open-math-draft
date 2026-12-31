"""Check the Lean transcript and exercise the two-block proof with formal words."""
from pathlib import Path
import re

folder = Path(__file__).resolve().parent
source = (folder / 'Solution_Full.lean').read_text()
log = (folder / 'lean.log').read_text()
if 'Lean (version 4.33.1,' not in log:
    raise RuntimeError('Expected Lean 4.33.1')
if re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial|extern|implemented_by)\b', source):
    raise RuntimeError('Unexpected declaration or proof device')
if re.search(r'warning:|error:|sorryAx', log, re.I):
    raise RuntimeError('Lean diagnostic in transcript')
decls = re.findall(r'^(?:def|theorem|lemma)\s+(\w+)', source, re.M)
prints = re.findall(r'^#print axioms\s+(\w+)$', source, re.M)
if prints != decls or not {'two_inter_three_iff', 'finite_prime_basis'}.issubset(decls):
    raise RuntimeError('Missing result or dependency report')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name in decls:
    pattern = (r"^'GrauRibas\." + re.escape(name) +
               r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$")
    match = re.search(pattern, log, re.M)
    if not match:
        raise RuntimeError('Missing dependency report for ' + name)
    deps = {s.strip() for s in (match.group(1) or '').split(',') if s.strip()}
    if not deps <= allowed:
        raise RuntimeError('Unexpected dependencies for ' + name + ': ' + repr(deps))
print(f'Lean transcript checked for {len(decls)} declarations.')

# Strings represent free words. A transpose is licensed only at a prefix
# made of exactly k copies of the same generator. A rotation preserves
# each block internally. The tests also use composite and empty tails.
def transpose(word, k, x, y):
    if word != 'a' * k + x + y:
        raise ValueError('wrong inputs for the symmetry implication')
    return 'a' * k + y + x


def exercise():
    cases = 0
    for k in range(1, 33):
        for m in range(1, 33):
            A, B = 'a'*k, 'a'*m
            for b, c in [('b', 'c'), ('bdb', 'eec'), ('', 'c'), ('b', '')]:
                start = 'a'*(k+m) + b + c
                w = transpose(start, k, B+b, c)
                assert w == (A+c)+(B+b)
                cut = len(A+c)
                rotated = w[cut:]+w[:cut]
                end = transpose(rotated, m, b, A+c)
                assert end == 'a'*(k+m) + c + b
                if b and c:
                    assert end not in (start+start)[:-1]
                    assert transpose(w, k, c, B+b) == start
                cases += 1
    print(f'Checked {cases} word traces and negative controls for rotation alone.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the word checks')
    exercise()
