#!/usr/bin/env python3
"""Count the product exactly and cross-check all the proper fixed sections.

Only the 89 special faces are expanded.  A nonempty free face has trivial
stabilizer, and its rank polynomial is (1+16t)^4.  Lean proves the lattice,
action, interval and link statements directly, without relying on this script.
"""
from collections import Counter
from itertools import product
from math import comb

I = range(4)
masks = range(16)


def j(i):
    return 1 if i == 0 else 0


def bit(mask, i):
    return (mask >> i) & 1


def special_faces():
    yield frozenset()
    for i, s in product(I, range(2)):
        pins = [(i, s, j(i), b) for b in range(2)]
        for p in pins:
            yield frozenset([p])
        remaining = [k for k in I if k not in (i, j(i))]
        for states in product((None, 0, 1), repeat=2):
            yield frozenset(pins + [(i, s, k, t) for k, t in zip(remaining, states)
                                    if t is not None])


def move(face, mask):
    return frozenset((i, s ^ bit(mask, i), k, t ^ bit(mask, k))
                     for i, s, k, t in face)


def support(face):
    return sum(1 << i for i in I if move(face, 1 << i) != face)


def label(mask):
    return ''.join(str(i) for i in I if bit(mask, i)) or '-'


def check_sections(faces):
    for f in faces:
        for g in faces:
            assert f & g in faces
            if any(f <= h and g <= h for h in faces):
                assert f | g in faces
        for a in masks:
            assert move(f, a) in faces
            assert (move(f, a) == f) == (not (a & support(f)))
            for b in masks:
                assert move(move(f, a), b) == move(f, a ^ b)
    # A free color has 16 labels and translation acts regularly on them.
    for a, g in product(masks, repeat=2):
        assert ((a ^ g) == g) == (a == 0)
    print('active  proper-elements  flag-lengths  number-of-flags')
    for active in range(15):
        sub = {f for f in faces if support(f) & (15 ^ active) == 0}

        def walk(f):
            bigger = [v for v in sub if f < v]
            if not bigger:
                return Counter({0: 1})
            paths = Counter()
            for v in bigger:
                if not any(w < v for w in bigger):
                    for n, count in walk(v).items():
                        paths[n+1] += count
            return paths

        counts = walk(frozenset())
        assert list(counts) == [bin(active).count('1')]
        print(f'{label(active):6} {len(sub)-1:16} {list(counts)!s:13} {sum(counts.values()):15}')


def main():
    faces = set(special_faces())
    p = Counter(map(len, faces))
    assert [p[i] for i in range(5)] == [1, 16, 8, 32, 32]
    check_sections(faces)
    ranks = [sum(p[i] * comb(4, r-i) * 16**(r-i) for i in range(r+1))
             for r in range(5)] + [1]
    supports = Counter(support(f) for f in faces)
    supports[0] += 1  # adjoined maximum
    supports[15] += sum(ranks) - len(faces) - 1
    assert all(supports[a] % (1 << bin(a).count('1')) == 0 for a in masks)
    assert [m for m in masks if not supports[m]] == [7, 11]
    assert ranks == [1, 80, 2568, 41504, 342048, 1]
    assert sum(supports.values()) == sum(ranks) == 386202
    print('Ranks including the endpoints', ranks)
    print('Total elements', sum(ranks))
    print('Support counts', {label(a): supports[a] for a in masks})


if __name__ == '__main__':
    main()
