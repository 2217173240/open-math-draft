"""Independent brute-force checks for every m and 0 <= n <= 4 (Python 3.9+)."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import isqrt

cache = lru_cache(maxsize=None)
size = getattr(int, "bit_count", lambda x: bin(x).count("1"))


@cache
def f(n, a, b):
    if n == 0:
        return min(a, b)
    h = 1 << (n - 1)
    return f(n-1, min(a, h), (b+1)//2) + f(n-1, max(a-h, 0), b//2)


def roots(n, m):
    N = 1 << n
    scores = {(a, b): N-b+f(n, a, b)
              for a, b in product(range(N+1), repeat=2) if a-f(n, a, b) >= m}
    p = min(scores.values())
    return p, [r for r in scores if scores[r] == p]


@cache
def generate(n, a, b):
    if not n:
        return {(a, b)}
    h = 1 << (n-1)
    nodes = set()
    for l in range((a+1)//2, min(a, h)+1):
        for k in range((b+1)//2, min(b, h)+1):
            if f(n-1, l, k) + f(n-1, a-l, b-k) != f(n, a, b):
                continue
            left = generate(n-1, l, k)
            right = generate(n-1, a-l, b-k)
            found = False
            for (A, C), (B, D) in product(left, right):
                if B & ~A or D & ~C:
                    continue
                found = True
                nodes.add((A | (B << h), C | (D << h)))
            assert found, ("incompatible split", n, a, b, l, k)
    return nodes


def members(mask):
    while mask:
        t = mask & -mask
        yield t.bit_length()-1
        mask ^= t


def direct(n):
    N = 1 << n
    lower = [sum(1 << y for y in range(N) if y & x == y) for x in range(N)]
    upper = [sum(1 << y for y in range(N) if y & x == x) for x in range(N)]
    ideals, closures = [], []
    scores, winners = [N+1]*(N+1), [set() for _ in range(N+1)]
    for family in range(1 << N):
        down = up = 0
        for x in members(family):
            down |= lower[x]
            up |= upper[x]
        if down == family:
            ideals.append(family)
        closures.append(down | up)
        m, p = size(family), size(down | up)
        if p < scores[m]:
            scores[m] = p
            winners[m].clear()
        if p == scores[m]:
            winners[m].add(family)
    return ideals, closures, scores, winners


def all_products(n, ideals):
    # Enumerate complementary coordinate blocks in the original cube.
    N = 1 << n
    boxes = set()
    for left in range(N):
        right = (N-1) ^ left
        lo = [d for d in ideals if d and all((x & ~left) == 0 for x in members(d))]
        hi = [d for d in ideals if d and all((x & ~right) == 0 for x in members(d))]
        for a, b in product(lo, hi):
            # Complement every point of b on the right block to get an upset.
            boxes.add(sum(1 << (x | (right ^ y)) for x in members(a) for y in members(b)))
    return boxes


def check(n):
    N = 1 << n
    full = (1 << N)-1
    ideals, closures, scores, winners = direct(n)
    by_size = defaultdict(list)
    for a, b in product(ideals, repeat=2):
        by_size[size(a), size(b)].append((a, b))
    assert len(by_size) == (N+1)**2
    for (a, b), pairs in by_size.items():
        opt = min(size(d & v) for d, v in pairs)
        assert opt == f(n, a, b)
        assert generate(n, a, b) == {(d, v) for d, v in pairs if size(d & v) == opt}
    boxes = all_products(n, ideals)
    prod_counts = []
    for m in range(N+1):
        p, best = roots(n, m)
        assert p == scores[m]
        generated = set()
        for root in best:
            for d, v in generate(n, *root):
                for c in combinations(members(d & ~v), m):
                    family = sum(1 << x for x in c)
                    assert closures[family] == (d | (full ^ v))
                    generated.add(family)
        assert generated == winners[m], (n, m)
        discriminant = (p+m)**2-4*N*m
        prod_counts.append(len(winners[m] & boxes))
        assert bool(prod_counts[-1]) == (m > 0 and discriminant >= 0 and
                                         isqrt(discriminant)**2 == discriminant)
    print(f"n={n} families={1<<N} ideal_pairs={len(ideals)**2}")
    print("  profile", scores)
    print("  witnesses", list(map(len, winners)))
    print("  products", prod_counts)


if __name__ == "__main__":
    for dimension in range(5):
        check(dimension)
    p, best = roots(6, 8)
    assert p == 38 and (p+8)**2-4*64*8 == 68
    print("n=6 m=8 cost=38 discriminant=68 roots", best)
    print("All checks passed.")
