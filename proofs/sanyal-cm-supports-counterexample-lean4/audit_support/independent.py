#!/usr/bin/env python3
"""Independent exhaustive referee check for arXiv:2612.45590, Question 7.2.

Python 3.10+, standard library only. Run without -O. No input or network.
Ranks are over Q by integer column reduction. No code from the submission.
"""
import sys
from array import array
from collections import Counter, defaultdict
from itertools import combinations
from math import comb

if not __debug__ or sys.version_info < (3, 10):
    raise RuntimeError("Use Python 3.10+ with assertions enabled")


def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b


def boundary_rank(cells, target):
    """Exact rank of alternating deletion. The adjacent boundary gives a cap.

    Each cell is a set of vertices encoded by bits in their orientation order.
    Stop only at a certified upper bound, otherwise exhaust the columns.
    Multiplying a column by a nonzero pivot preserves rank over Q.
    """
    pivots = {}
    for s in cells:
        if len(pivots) == target:
            break
        v = {s ^ b: (-1 if k & 1 else 1) for k, b in enumerate(bits(s))}
        while v:
            i = max(v)
            if i not in pivots:
                pivots[i] = v
                break
            w = pivots[i]
            a, b = w[i], v[i]
            if a != 1:
                v = {row: c * a for row, c in v.items()}
            for row, c in w.items():
                z = v.get(row, 0) - c * b
                if z:
                    v[row] = z
                else:
                    v.pop(row, None)
    return len(pivots)


def homology(layers):
    """Return Betti vector starting in degree -1, chain sizes, differential ranks."""
    assert layers[0] == [0]
    sizes = tuple(map(len, layers))
    ranks = [0]
    for d, cells in enumerate(layers[1:]):
        # d*d=0, since opposite orders of deleting any two bits cancel.
        r = boundary_rank(cells, sizes[d] - ranks[d])
        ranks.append(r)
    betti = tuple(s - r - t for s, r, t in zip(sizes, ranks, ranks[1:] + [0]))
    assert min(betti) >= 0
    return betti, sizes, tuple(ranks)


def order_homology(vertices, n):
    """All strictly nested chains in the given set-inclusion poset."""
    layers = [[0]] + [[] for _ in range(n)]
    def grow(last, s, k):
        for i, v in enumerate(vertices):
            if last != v and last & v == last:
                new = s | (1 << i)
                layers[k].append(new)
                grow(v, new, k+1)
    # vertices will always be nonempty subsets
    grow(0, 0, 1)
    return homology(layers)


# Coordinate/bit convention is the source's 1,2,3,4. Use four reflection
# permutations, never a precomputed formula for the stabilizer of a face.
axes = (1, 2, 3, 4)
swapper = {1: 2, 2: 1, 3: 1, 4: 1}
tags = [('u', c, g) for g in range(16) for c in axes]
tags += [('p', i, s, b) for i in axes for s in (0, 1) for b in (0, 1)]
# Include even the nonphysical slots of the Lean inductive type, rejecting
# those forbidden by readiness rather than silently deleting them.
tags += [('w', i, s, k, t) for i in axes for s in (0, 1) for k in axes for t in (0, 1)]
event = {t: 1 << n for n, t in enumerate(tags)}
assert len(event) == 144
free = (1 << 64) - 1


def compatible(a, b):
    if a[0] == 'u' or b[0] == 'u':
        return a[:2] != b[:2] or a == b
    return a[1:3] == b[1:3] and (a[0] == 'p' or b[0] == 'p' or a[3] != b[3] or a == b)


def reflect(t, k, alternative):
    kind, i, s, *rest = t
    if kind == 'u':
        return kind, i, s ^ (1 << (k-1))
    # Independent stress test only. Relabel the three slots other than i
    # by transposing j(i) with the partner of i in (12)(34).
    if alternative:
        old, new = swapper[i], (2, 1, 4, 3)[i-1]
        k = {old: new, new: old}.get(k, k)
    if kind == 'p':
        return kind, i, s ^ (i == k), rest[0] ^ (swapper[i] == k)
    return kind, i, s ^ (i == k), rest[0], rest[1] ^ (rest[0] == k)


def enumerate_faces():
    forbidden, needs = {}, {}
    for t, b in event.items():
        forbidden[b] = sum(u for a, u in event.items() if not compatible(t, a))
        needs[b] = 0
        if t[0] == 'w':
            _, i, s, k, _ = t
            if k in (i, swapper[i]):
                forbidden[b] |= b
            needs[b] = event['p', i, s, 0] | event['p', i, s, 1]
    assert sum(bool(forbidden[b] & b) for b in event.values()) == 32
    words = {}
    for r in range(5):
        for group in combinations(event.values(), r):
            x = sum(group)
            for b in group:
                if forbidden[b] & x or needs[b] & x != needs[b]:
                    break
            else:
                words[x] = len(words)
    print("Raw candidate subsets", sum(comb(144, k) for k in range(5)))
    print("Faces by size", sorted(Counter(x.bit_count() for x in words).items()))
    print("Including the separate top", len(words)+1)
    assert len(words)+1 == 386202
    return words


def actions(words, alternative=False):
    top = len(words)
    gens = []
    for k in axes:
        perm = {b: event[reflect(t, k, alternative)] for t, b in event.items()}
        assert all(perm[perm[b]] == b for b in perm)
        # Image by a tag permutation preserves and reflects inclusion.
        g = array('I', (words[sum(perm[b] for b in bits(x))] for x in words))
        g.append(top)
        gens.append(g)
    supports = Counter()
    fixed = [[] for _ in range(16)]
    for ix in range(top+1):
        orbit = [ix]
        for g in gens:
            orbit += [g[j] for j in orbit]
        support = sum(1 << i for i, g in enumerate(gens) if g[ix] != ix)
        supports[support] += 1
        assert len(set(orbit)) == 1 << support.bit_count()
        for a, iy in enumerate(orbit):
            assert (ix == iy) == (a & support == 0)
            if a and ix == iy and ix < top:
                fixed[a].append(ix)
            for i, g in enumerate(gens):
                # This includes squares, commutation and action by insertion.
                assert g[iy] == orbit[a ^ (1 << i)]
    print("Product checks including endpoints", (top+1)*16)
    print("Supports in mask order", [supports[k] for k in range(16)])
    assert set(range(16)) - supports.keys() == (set() if alternative else {7, 11})
    assert supports[0] == 2
    return fixed


def sections(words, fixed, alternative=False):
    allfaces = list(words)
    proper = {x for x in words if not x & free}
    # Free parts intersect componentwise. Special restrictions are closed
    # under all intersections, including pairs without common upper face.
    assert all((x & y) in proper for x in proper for y in proper)
    print("D in source labels, fixed sizes including endpoints, rank profile, flags")
    for a in range(1, 16):
        f = [allfaces[j] for j in fixed[a]]
        assert all(x in proper for x in f)
        for x in f:
            for y in f:
                assert x & y in f
                if x | y in words:
                    assert x | y in f
        # Compute covers by exhaustive intermediate-point tests. Do not
        # reuse the rank function or slot assignment of the Lean solution.
        rank, paths, maxima = {0: 0}, {0: 1}, set(f)
        for y in f[1:]:
            lower = [x for x in f if x != y and x & y == x]
            maxima.difference_update(lower)
            pred = [x for x in lower if not any(x != z and x & z == x for z in lower)]
            levels = {rank[x]+1 for x in pred}
            assert len(levels) == 1
            rank[y] = levels.pop()
            paths[y] = sum(paths[x] for x in pred)
        height = 5 - a.bit_count()
        assert {rank[x]+1 for x in maxima} == {height}
        profile = [list(rank.values()).count(i) for i in range(height)] + [1]
        print(''.join(str(i) for i in axes if a & (1 << (i-1))), len(f)+1, profile,
              sum(paths[x] for x in maxima))
        if not alternative and a in (4, 8):
            b, _, _ = order_homology(f[1:], height-1)
            print("  reduced Betti numbers of this section", b)
            assert b == (0, 5, 0, 0)


def lower_checks(words):
    """Classify every [0,y] below top by its actual incidence on local bits."""
    shapes = Counter()
    additions = defaultdict(list)
    for y in words:
        masks = [0]
        for b in bits(y):
            masks += [x | b for x in masks]
        family = tuple(i for i, x in enumerate(masks) if x in words)
        shapes[family] += 1
        for b in bits(y):
            if y ^ b in words:
                additions[y ^ b].append(b)
    assert all((x in additions) == (x.bit_count() < 4) for x in words)
    distribution, chains = Counter(), Counter()
    mu_top = 0
    for family, times in sorted(shapes.items()):
        y = family[-1]
        mu, counts = {}, {}
        for u in family:
            below = [v for v in family if v != u and v & u == v]
            mu[u] = -sum(mu[v] for v in below) if u else 1
            counts[u] = Counter({1: 1})
            for v in below:
                for length, c in counts[v].items():
                    counts[u][length+1] += c
            for v in family:
                # All pairs lying under any finite upper bound have their
                # union as join. Otherwise the only upper bound is top.
                assert u | v in family and u & v in family
                if u != v and u & v == u:
                    assert any(u | b in family for b in bits(v ^ u))
        mu_top -= times * mu[y]
        for length, c in counts[y].items():
            chains[length] += times*c
        for x in family[:-1]:
            n = (x ^ y).bit_count()-1
            interior = [z for z in family[:-1] if z != x and z & x == x]
            betti, _, _ = order_homology(interior, n)
            assert not any(betti[:-1])
            distribution[(n+1, betti[-1])] += times
    print("Distinct local lower ideals", len(shapes))
    print("Intervals below top (gap, top Betti) => multiplicity", sorted(distribution.items()))
    print("Number of strict pairs below top", sum(distribution.values()))
    # Every interval with an m-vertex chain in it is one chain of m+2
    # vertices. Such a chain either ends at top or consists of faces.
    links = [chains[m+2]+chains[m+1] for m in range(5)]
    assert max(chains) == 5
    print("All chains with interval endpoints, indexed by number of internal vertices", links)
    print("Direct Mobius value at (bottom,top)", mu_top)
    assert links[0] == sum(distribution.values()) + len(words)
    return additions, sum(distribution.values()), mu_top


def upper_checks(words, additions, mu_top):
    """Atom-join retract of each (x,top), including x=bottom.

    Map y to the union of all covers of x contained in y. This is nonempty
    above x by the interpolation tests and exists by the closure checks.
    It is order preserving, idempotent and <= identity. The image is the
    nonempty face poset of the complex enumerated here. Indeed each cover
    adds one bit, so any subset of atoms with a finite upper bound has
    their distinct added bits as its join above x. The poset homotopy and
    barycentric subdivision equivalences preserve reduced homology.
    """
    dist = Counter()
    for x in words:
        n = 4-x.bit_count()
        if not n:
            dist[(0, 0, (1,), (0,), (1,))] += 1
            continue
        vertices = sorted(additions[x])
        layers = [[0], vertices] + [[] for _ in range(n-1)]
        def grow(s, k, pos):
            for j in range(pos, len(vertices)):
                t = s | vertices[j]
                if x | t in words:
                    layers[k].append(t)
                    if k < n:
                        grow(t, k+1, j+1)
        if n > 1:
            for i, b in enumerate(vertices):
                grow(b, 2, i+1)
        betti, sizes, ranks = homology(layers)
        assert not any(betti[:-1])
        if x == 0:
            assert betti[-1] == -mu_top
        dist[(n, (x & free).bit_count(), sizes, ranks, betti)] += 1
    print("Intervals to top: slots, occupied free colors (0 for covers), sizes, ranks, Betti, multiplicity")
    for key, value in sorted(dist.items()):
        print(*key, value)
    assert sum(dist.values()) == len(words)
    return len(words)


if __name__ == '__main__':
    words = enumerate_faces()
    sections(words, actions(words))
    additions, lower, mu_top = lower_checks(words)
    upper = upper_checks(words, additions, mu_top)
    print("All open intervals certified", lower+upper)
    del additions
    print("Different question: change the action on the same unlabelled poset")
    sections(words, actions(words, alternative=True), alternative=True)
    print("PASS")
