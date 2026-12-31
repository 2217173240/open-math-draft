#!/usr/bin/env python3
"""Reconstruct and compare the two substitution tables in Solution_Full.lean.

All polynomial vectors have their constant coefficient first. This independent
check uses only the Python standard library. The proof in Lean checks the
actual table entries and requires neither this script nor the search procedure.
"""
from pathlib import Path
from functools import lru_cache

S = (1, 1, 1, 1, 1)


def check(p, initial, size):
    def combine(f, g, t):
        """f - t*g, preserving the size of the longer vector."""
        n = max(len(f), len(g))
        return tuple((a - t*b) % p for a, b in
                     zip(f + (0,)*(n-len(f)), g + (0,)*(n-len(g))))

    def linear(f, a):
        return combine(f, (0,) + f, -a)

    def continuant(word):
        older, last = (), (1,)
        for a, b in word:
            older, last = last, combine(linear(last, a), (0, 0) + older, b)
        return last

    @lru_cache(None)
    def first_four(v):
        old, cur = S, v
        labels = []
        c = 1
        for j in range(4):
            assert len(cur) == 4-j and cur[0] and old[0]
            b = cur[0] * pow(old[0], -1, p) % p
            a = (b*old[1] - (cur + (0,))[1]) * pow(cur[0], -1, p) % p
            numerator = combine(linear(cur, a), old, b)
            assert numerator[:2] == (0, 0)
            labels.append((a, b))
            c = c*b % p
            old, cur = cur, numerator[2:]
        assert not cur and c == old[0]
        assert continuant(labels) == S
        assert tuple(labels[0][1]*x % p for x in continuant(labels[1:])) == v
        return tuple(labels), c, continuant(labels[:3])

    def block(v, s):
        word, c, q = first_four(v)
        a, b = s
        assert b
        last = b * pow(c, -1, p) % p
        w = combine((0, 0, 0, -1-a), q, last)
        return word + ((p-1, last),), w

    root = initial, first_four(initial)[0][0]
    edges, image = {root: None}, {initial: initial}
    rounds = 0
    while any(value is None for value in edges.values()):
        before = sum(value is not None for value in edges.values())
        for edge, done in list(edges.items()):
            v, s = edge
            if done is not None or v not in image:
                continue
            word, w = block(v, s)
            u = image[v]
            children = []
            for t in word:
                child = u, t
                children.append(child)
                edges.setdefault(child, None)
                u = block(*child)[1]
            assert image.setdefault(w, u) == u
            edges[edge] = children
        assert sum(value is not None for value in edges.values()) > before
        assert len(edges) <= size[1]
        rounds += 1

    assert (len(image), len(edges)) == size and edges[root][0] == root
    vertex_id = {v: i for i, v in enumerate(image)}
    edge_id = {e: i for i, e in enumerate(edges)}

    def csv(values):
        return ','.join(map(str, values))

    rows = []
    for edge, children in edges.items():
        v, s = edge
        word, w = block(*edge)
        assert [t for _, t in children] == list(word)
        assert children[0][0] == image[v]
        for child, successor in zip(children, children[1:]):
            assert block(*child)[1] == successor[0]
        assert block(*children[-1])[1] == image[w]
        ids = [vertex_id[v], vertex_id[w]] + [edge_id[t] for t in children]
        rows.append('⟨⟨' + csv(s) + '⟩,' + csv(ids) + '⟩')

    vertices = ['((' + csv(v) + '),' + str(vertex_id[image[v]]) + ')' for v in image]
    source = Path(__file__).with_name('Solution_Full.lean').read_text(encoding='utf-8')
    for name, seq in [('edges', rows), ('vertices', vertices)]:
        actual = source.split(f'private def {name}{p} :', 1)[1].split('#[', 1)[1].split(']', 1)[0]
        assert ''.join(actual.split()) == ','.join(seq), (name, p)
    print(f'F_{p}: {len(image)} vertices, {len(edges)} edges, {rounds} passes. '
          'All links and identities checked, both Lean arrays matched.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that assertions are enabled.')
    check(3, (1, 1, 0, 0), (5, 9))
    check(7, (6, 2, 5, 1), (111, 208))
