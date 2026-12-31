#!/usr/bin/env python3
"""Finite adversarial checks for the symmetric gap. Python 3.9+, standard library.

Run with python3 check.py. No file, network, Lean or solver dependencies.
Assertions deliberately include negative controls. These experiments do not
establish a statement quantified over all operads or all fields.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

counts = Counter()


# A planar tree with injectively named leaves, evaluated in the free symmetric
# operad. Each vertex keeps an ordered list of children. Different leaf orders
# are independent, so a hidden permutation cannot disappear.
def corolla(m):
    return 0 if m == 1 else tuple(range(m))


def rename(tree, images):
    if isinstance(tree, int):
        return images[tree]
    return tuple(rename(t, images) for t in tree)


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def right(tree, p):
    return rename(tree, inverse(p))


def consecutive(x, m, i, y, n):
    # Direct partial composition in the source convention.
    if x is None or y is None:  # None denotes a zero vector, including P(0).
        return None
    cols = list(range(m + n - 1))
    cols[i:i + n] = [rename(y, range(i, i + n))]
    return rename(x, cols)


def slot(m, i, j):
    return i if j == 0 else m + j - 1


def named(x, m, i, y, n):
    z = consecutive(x, m, i, y, n)
    if z is None:
        return None
    old = list(range(m))
    old[i:i + 1] = [i] + list(range(m, m + n - 1))
    return rename(z, old)


def check_names():
    # Permutations moving names across the boundary of a canonical summand.
    def transport(S, x, p):
        T = tuple(sorted(p[a] for a in S))
        rank_move = tuple(T.index(p[a]) for a in S)
        return T, right(x, inverse(rank_move))

    perms = tuple(permutations(range(5)))
    for n in range(1, 6):
        for S in combinations(range(5), n):
            x = corolla(n)
            for p in perms:
                T, y = transport(S, x, p)
                assert rename(y, T) == rename(x, tuple(p[a] for a in S))
                for t in range(4):
                    q = list(range(5))
                    q[t], q[t + 1] = q[t + 1], q[t]
                    assert transport(T, y, q) == transport(S, x, tuple(q[j] for j in p))
                    counts["transport"] += 1

    for m, n in product(range(1, 6), repeat=2):
        x, y = corolla(m), corolla(n)
        for i in range(m):
            assert named(x, m, i, None, 0) is None
            assert named(x, m, i, 0, 1) == x == named(0, 1, 0, x, m)
            z = consecutive(x, m, i, y, n)
            a = named(x, m, i, y, n)
            for p in permutations(range(m)):
                # E3.1.4. Lift the right permutation with its moved block.
                lift = []
                for j in range(m + n - 1):
                    if i <= j < i + n:
                        lift.append(p[i] + j - i)
                    else:
                        b = p[j if j < i else j - n + 1]
                        lift.append(b if b < p[i] else b + n - 1)
                assert consecutive(right(x, p), m, i, y, n) == right(
                    consecutive(x, m, p[i], y, n), lift)
                extended = p + tuple(range(m, m + n - 1))
                assert named(rename(x, p), m, p[i], y, n) == rename(a, extended)
                counts["outer"] += 1
                counts["wrong_inverse"] += named(right(x, p), m, p[i], y, n) != rename(a, extended)
                counts["missing_reblock"] += consecutive(rename(x, p), m, p[i], y, n) != rename(z, extended)
            for q in permutations(range(n)):
                lift = list(range(m + n - 1))
                lift[i:i + n] = [i + b for b in q]
                assert consecutive(x, m, i, right(y, q), n) == right(z, lift)
                moved = list(range(m + n - 1))
                for j in range(n):
                    moved[slot(m, i, j)] = slot(m, i, q[j])
                assert named(x, m, i, rename(y, q), n) == rename(a, moved)
                counts["inner"] += 1
            for r in range(1, 6):
                w = corolla(r)
                for j in range(n):
                    b = named(y, n, j, w, r)
                    assert named(x, m, i, b, n + r - 1) == named(
                        a, m + n - 1, slot(m, i, j), w, r)
                    counts["nested"] += 1
                for j in range(m):
                    if i == j:
                        continue
                    u = named(a, m + n - 1, j, w, r)
                    v = named(named(x, m, j, w, r), m + r - 1, i, y, n)
                    # Fresh r-1 labels precede n-1 on the right.
                    p = list(range(m)) + list(range(m + n - 1, m + n + r - 2)) + list(range(m, m + n - 1))
                    assert sorted(p) == list(range(m + n + r - 2))
                    assert rename(v, p) == u
                    counts["parallel"] += 1
                    counts["missing_block_swap"] += (v != u)
    for k in ("wrong_inverse", "missing_reblock", "missing_block_swap"):
        assert counts[k]


# Integer group ring of S_3. No division or semisimplicity.
def multiply(x, y):
    z = Counter()
    for p, a in x.items():
        for q, b in y.items():
            z[tuple(p[i] for i in q)] += a * b
    return {p: v for p, v in z.items() if v}


def check_blocks():
    d = {(1, 0, 2): 1, (0, 2, 1): -1}
    assert multiply(multiply(d, d), d) == {p: 3 * x for p, x in d.items()}
    # Signed and ordinary actions on unordered pairs. Test all r^2 by r^2
    # separation entries. The starting vector is not an exterior eigenvector.
    for modulus, sign, r in product((0, 2, 3, 5), (1, -1), range(1, 6)):
        def red(a):
            return a % modulus if modulus else a

        def plus(x, y, k=1):
            z = {p: red(x.get(p, 0) + k * y.get(p, 0)) for p in x.keys() | y.keys()}
            return {p: a for p, a in z.items() if a}

        def swap(x, i, j):
            move = {i: j, j: i}
            return {tuple(sorted(move.get(a, a) for a in p)): red(sign * c)
                    for p, c in x.items()}

        def diff(x, a):
            return plus(swap(x, a, a + 1), swap(x, a + 1, a + 2), -1)

        def ab(x):
            return diff(diff(x, 3), 0)

        def exterior(x, i):
            return swap(x, 6 + 2*i, 7 + 2*i)

        v = {(0, 3): 1, (6, 8): 1}
        assert ab(v)
        for i in range(2*r):
            u = exterior(v, i)
            candidates = [plus(v, u, c) for c in (1, -1)]
            ok = [t for t in candidates if ab(t)]
            if ok:
                v = ok[0]
            else:
                assert modulus == 2
                counts["char2_fallbacks"] += 1
                if i == 0:
                    assert v != u
                v = ab(v)
                assert ab(ab(v)) == v
            assert ab(v)
            assert all(not plus(exterior(v, j), v, -sign) for j in range(i + 1))
        pairs = list(product(range(r), range(r, 2*r)))
        for i, j in pairs:
            # Independent construction by moving the two active letters
            # of each selected transposition. Test all four possible choices.
            for a, b in product((0, 1), (3, 4)):
                w = v
                for k, u in [(a, i), (b, j)]:
                    for h in (0, 1):
                        w = swap(w, k + h, 6 + 2*u + h)
                t = plus(exterior(w, j), w, -sign)
                if plus(exterior(t, i), t, -sign):
                    break
            else:
                raise AssertionError("No separating witness")
            for k, l in pairs:
                t = plus(exterior(w, l), w, -sign)
                assert bool(plus(exterior(t, k), t, -sign)) == ((i, j) == (k, l))
                counts["separation_entries"] += 1


# Two nontrivial families with exactly one named input. In Li's S_{k[t]}
# only that input accepts a nonunit. In Perm any other input accepts an
# operation via its augmentation. The field characteristic may divide n.
def compose(x, i, y, p, perm):
    m, n = len(x), len(y)
    if n == 1:
        return tuple(a * y[0] % p for a in x)
    out = [0] * (m + n - 1)
    for j, a in enumerate(x):
        if i == j:
            for k, b in enumerate(y):
                out[slot(m, i, k)] = a * b % p
        elif perm:
            out[j] = a * sum(y) % p
    return tuple(out)


def vectors(p, n):
    return product(range(p), repeat=n)


def check_pointed():
    for p, perm in product((2, 3, 5), (False, True)):
        test = (1, p - 1, 0, 0, 0)  # A translated single difference.
        values = [x for n in range(1, 4) for x in vectors(p, n) if any(x)]
        for x, y in product(values, repeat=2):
            # Stronger than the ordered ideal product condition in this sample.
            assert any(any(compose(x, i, y, p, perm)) for i in range(len(x)))
            counts["nonzero_ordered_pairs"] += 1
        for m in range(2, 7):
            image = set()
            edge = set()
            for x in vectors(p, m):
                probes = [compose(x, i, test, p, perm) for i in range(m)]
                assert [any(v) for v in probes] == [a != 0 for a in x]
                image.add(probes[0])
                if not any(probes[1]):
                    edge.add(probes[0])
                if not perm and any(x):
                    # A generator in its active input isolates a nonzero
                    # coefficient. Basis insertions and translations give a tail.
                    i = next(j for j, a in enumerate(x) if a)
                    assert sum(bool(a) for a in compose(x, i, (1, 0), p, perm)) == 1
                counts["marked_vectors"] += 1
            assert len(image) == p and image == edge
        # Measure the induced map on A(5) by testing all multiples of e_0.
        for n in range(2, 5):
            for g in vectors(p, n):
                def after(c):
                    u = compose((c, 0, 0, 0, 0), 1, g, p, perm)
                    return compose(u, 0, test, p, perm)
                size = len({after(c) for c in range(p)})
                side = any(compose(compose((1, 0), 0, test, p, perm), 1, g, p, perm))
                assert side == bool(perm and sum(g) % p)
                assert size == (p if side else 1)
                counts["injective_shifts" if side else "zero_shifts"] += 1


# A small operad with trivial actions, unit and two binary letters.
# Its only nonzero product of nonunits is a o_i b = c (ternary) at either
# slot. Every double insertion of nonunits vanishes. Here the order matters.
def check_ordered():
    for p in (2, 3, 5):
        unit, a, b, c = (1, 1), (2, 1, 0), (2, 0, 1), (3, 1)
        elements = [(n,) + x for n in range(1, 4) for x in vectors(p, 2 if n == 2 else 1) if any(x)]

        def mul(f, g):
            if f is None or g is None:
                return None
            if f[0] == 1 or g[0] == 1:
                scalar, v = (f[1], g) if f[0] == 1 else (g[1], f)
                return (v[0],) + tuple(scalar * t % p for t in v[1:])
            if f[0] == g[0] == 2 and f[1] and g[2]:
                return (3, f[1] * g[2] % p)
            return None

        def principal(x):
            # All homogeneous nonzero elements of the ideal.
            if x[0] == 1:
                return set(elements)
            result = {mul((1, t), x) for t in range(1, p)}
            if x[0] == 2:
                result.update(mul((1, t), c) for t in range(1, p))
            assert all(v is None or v in result for f in result for g in elements
                       for v in (mul(f, g), mul(g, f)))
            return result

        ideals = {x: principal(x) for x in elements}
        assert any(mul(f, g) for f in ideals[a] for g in ideals[b])
        assert not any(mul(f, g) for f in ideals[b] for g in ideals[a])
        for x, y in product(elements, repeat=2):
            by_product = any(mul(f, g) for f in ideals[x] for g in ideals[y])
            by_trees = any(mul(x, mul(h, y)) or (h[0] >= 2 and mul(mul(h, x), y))
                           for h in elements)
            assert by_product == by_trees
            counts["ordered_criterion"] += 1
        assert mul(unit, c) == c and not mul(c, c)


def check_sizes():
    # For each total leaf count L, dynamic programming asks whether some
    # tree avoids every edge whose two contracted arities are at least w.
    for w, M in product(range(2, 8), range(2, 5)):
        threshold = M*(w - 1) + w - 1
        for L in range(2, threshold + 4):
            possible = {1}
            for s in range(2, L + 1):
                if s >= w and L - s + 1 >= w:
                    continue
                if any(sum(t) == s for k in range(2, M + 1)
                       for t in combinations_with_replacement(sorted(possible), k)):
                    possible.add(s)
            if L >= threshold:
                assert L not in possible
            if L == threshold - 1:
                assert L in possible
            counts["tree_sizes"] += 1
    # Li's construction on k[t] and k[t,u] has dimensions n and n^2.
    # A commutative operad with arities 1 mod d checks sparse support.
    H2 = H3 = 0
    sparse = [0] * 8
    for n in range(1, 4097):
        H2 += n
        H3 += n*n
        assert 2*H2 == n*(n+1) and 6*H3 == n*(n+1)*(2*n+1)
        assert n*n <= 2*H2 <= 2*n*n and n**3 <= 3*H3 <= 3*n**3
        for d in range(1, 8):
            sparse[d] += ((n - 1) % d == 0)
            assert sparse[d] == 1 + (n - 1)//d
        counts["cumulative_cutoffs"] += 1
    # No floating logarithms. Spikes with limsup exponent 5/2 and deep
    # intervening troughs are a numerical negative control, not operads.
    H = 1
    for s in range(2, 11):
        N = 2**(2**s)
        assert H**2 < (N - 1)**4
        H += isqrt(N**5)
        assert N**5 <= H**2 < 4*N**5 and N**2 < H < N**3
        counts["spikes"] += 1


if __name__ == "__main__":
    check_names()
    check_blocks()
    check_pointed()
    check_ordered()
    check_sizes()
    print("All exact checks passed.")
    for key, value in sorted(counts.items()):
        print(f"{key} = {value}")
