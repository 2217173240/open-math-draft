"""Small exact checks. Not used by the Lean proof."""
from fractions import Fraction as F
from itertools import combinations_with_replacement as multisets
from functools import lru_cache
from collections import Counter

def mass(a, scale=1):
    return sum((F(1, scale*(p-1)+1) for p in a), F(0))

def ruler(k):
    return tuple(2**i+1 for i in range(k))

@lru_cache(None)
def has_cycle(a):
    # A state has one counter per label. An agent of counter zero may work.
    path, done = set(), set()
    def visit(state):
        if state in path:
            return True
        if state in done:
            return False
        path.add(state)
        later = tuple(max(0,x-1) for x in state)
        last = None
        for i, p in enumerate(a):
            if state[i] or last == p:
                continue
            last = p  # available labels at one period are interchangeable
            if visit(later[:i]+(p-1,)+later[i+1:]):
                return True
        path.remove(state)
        done.add(state)
        return False
    return visit((0,)*len(a))

T = F(30221,24480)
print("k  tested  failing  compressed  all periods >= 3")
for k in range(7):
    r = ruler(k)
    S = mass(r)
    count = Counter()
    for a in multisets(range(2,10), k):
        count['total'] += 1
        if has_cycle(a):
            continue
        count['fail'] += 1
        assert mass(a) <= S
        assert mass(a) < S or a == r
        if a and a[0]==2:
            count['two'] += 1
            b = tuple((p+1)//2 for p in a[1:])
            assert not has_cycle(b)
            v = r[:-1]
            for j in range(k):
                assert mass(b[:j]) <= mass(v[:j])
            assert (mass(v)-mass(b))/2 <= mass(v,2)-mass(b,2) <= S-mass(a)
        else:
            count['three'] += 1
            assert mass(a)+F(1,max(9,max(a,default=0)-1)) < T
    print(k, *(count[x] for x in ('total','fail','two','three')))
for k in range(4,7):
    correction=F(1,max(9,2**(k-1)-1))
    gap=T-mass(ruler(k))
    assert gap < correction
    print(f"k={k}: {gap} < {correction}")
assert T < mass(ruler(7))
print("S7 - T =",mass(ruler(7))-T)
