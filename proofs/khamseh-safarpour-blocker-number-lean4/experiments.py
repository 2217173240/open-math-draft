#!/usr/bin/env python3
"""Exact finite checks. The Lean proof uses no computation from this script."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product


def all_ranges(clique_bases, independent):
    return {
        b | frozenset(t)
        for b in clique_bases
        for t in product(*independent)
        if b.isdisjoint(t)
    }


def check_three():
    # A, B, C are the overlaps opposite X, Y, Z. Sort their sizes
    # by relabelling the three independent vertices. Common colours
    # have already been excluded by the size-(k-1) argument.
    n, tight = 0, []
    for a, b, c in combinations_with_replacement(range(4), 3):
        if b + c > 3:
            continue
        sizes = (a, b, c, 3-b-c, 3-a-c, 3-a-b, 3)
        parts, start = [], 0
        for r in sizes:
            parts.append(frozenset(range(start, start+r)))
            start += r
        A, B, C, U, V, W, outside = parts
        X, Y, Z = B|C|U, A|C|V, A|B|W
        assert len(X) == len(Y) == len(Z) == 3
        # Only counts in each atom matter for the single clique row.
        for counts in product(*(range(r+1) for r in sizes)):
            if sum(counts) != 3:
                continue
            n += 1
            J = frozenset().union(*(sorted(part)[:r] for part, r in zip(parts, counts)))
            ranges = all_ranges([frozenset([s]) for s in J], [X, Y, Z])
            assert min(map(len, ranges)) >= 3
            forced = {R for R in ranges if len(R) == 3}
            uncovered = {R for R in ranges if not any(H <= R for H in forced)}
            load = Counter(R - {s} for R in uncovered for s in R)
            assert not (set(load) & forced)
            maximum = max(load.values(), default=1)
            # One unit on each forced range and 1/maximum on all others
            # that have no forced subset is a feasible dual packing.
            mass = len(forced) + Fraction(len(uncovered), maximum)
            minimum = len(X|Y|Z) == 5 and J in (X, Y, Z)
            if minimum:
                assert len(forced) == 7 and not uncovered and mass == 7
                tight.append(((a, b, c), counts))
            else:
                assert mass > 7, (a, b, c, counts, mass)
    assert (n, len(tight)) == (202, 3)
    print(f"k=3: checked {n} normalized atom-count patterns; equality in {len(tight)}")
    for abc, counts in tight:
        print(f"  opposite overlaps {abc}, clique atom counts {counts}")


def check_upper():
    for k in range(3, 11):
        m, h = k//2, (k+1)//2
        J, W = frozenset(range(k)), frozenset(range(k, k+h))
        Y, Z = frozenset(range(m)) | W, frozenset(range(m, k+m))
        bases = [J - set(drop) for drop in combinations(J, 2)]
        ranges = all_ranges(bases, [J, Y, Z])
        cover = {J} | {J - {l} | {z} for l in J for z in W}
        forced = {R for R in ranges if len(R) == k}
        assert forced == cover and len(cover) == 1+k*h
        assert all(any(H <= R for H in cover) for R in ranges)
        print(f"k={k}: {len(ranges)} ranges, {len(cover)} forced and sufficient")


def check_arithmetic():
    checked = 0
    for k in range(3, 19):
        lower = k*(k*((k+1)//2)+1)
        for rho in range(k+1):
            # d,u,v,w count the four residual atoms outside the initial S.
            for d in range(min(2, rho), rho+1):
                for u, v in product(range(k-rho+1), repeat=2):
                    # S may also use external colours.
                    for w in range(max(2, 2*k+2-rho-d-u-v), k+1):
                        base = k*d*w + u*v*w
                        assert 4*base >= 3*k*k+4*k
                        if k == 3:
                            assert base >= 14
                        # Erase the colour chosen as the new representative.
                        for j in range(5):
                            after = [d, u, v, w]
                            if j < 4:
                                after[j] -= 1
                            a, x, y, z = after
                            if min(after) < 0 or (rho and not a):
                                continue
                            mass = k*a*z + x*y*z
                            assert 4*mass >= 3*k*k
                            assert base+(k-2)*mass >= lower
                            checked += 1
    print(f"k=3..18: checked {checked} residual-size and change tuples")


if __name__ == "__main__":
    check_three()
    check_upper()
    check_arithmetic()
