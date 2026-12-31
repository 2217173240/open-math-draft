#!/usr/bin/env python3
"""Direct integer verification by orbit counts and literal permutation sums.

Coordinates are u,x,y,R. The formal symbol R stands for sum(z_i^2, i=1..r).
Its powers have distinct degrees and the other variables are independent.
This file uses only Python's standard library.
"""
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial


def multiply(*factors):
    result = {(0, 0, 0, 0): 1}
    for f in factors:
        out = {}
        for a, b in product(result, f):
            key = tuple(i+j for i, j in zip(a, b))
            out[key] = out.get(key, 0) + result[a]*f[b]
        result = {key: value for key, value in out.items() if value}
    return result


@lru_cache(None)
def radial(r, k):
    """Group by the support of a term of R^k, then by ordered multiplicities."""
    if k == 0:
        return 1
    total = 0
    for j in range(1, min(k, r)+1):
        for exps in product(range(1, k+1), repeat=j):
            if sum(exps) != k:
                continue
            coefficient = factorial(k)
            weight = 1
            for a in exps:
                coefficient //= factorial(a)
                weight *= factorial(2*a)
            total += comb(r, j)*coefficient**2*weight
    return total


def ip(r, p, q):
    value = 0
    for key, c in p.items():
        u, x, y, k = key
        weight = factorial(u)*factorial(x)*factorial(y)*radial(r, k)
        value += weight*c*q.get(key, 0)
    return value


def gram(r, *family):
    return [[ip(r, p, q) for q in family] for p in family]


def permanent(matrix):
    result = 0
    for sigma in permutations(range(len(matrix))):
        term = 1
        for i, j in enumerate(sigma):
            term *= matrix[i][j]
        result += term
    return result


def verify():
    r, scale = 100000, 60
    u = {(1, 0, 0, 0): 1}
    a = {(0, 0, 0, 1): 1, (0, 1, 1, 0): -scale}
    b = {(0, 0, 0, 1): 1, (0, 1, 1, 0): scale, (0, 2, 0, 0): scale}
    c = {(0, 0, 0, 1): 1, (0, 1, 1, 0): scale, (0, 0, 2, 0): scale}
    assert ip(r, u, u) == 1
    assert all(i+j+k+2*l == 2 for p in (a, b, c) for i, j, k, l in p)
    p = multiply(u, a, b, c)
    assert len(p) == 7 and all(k != 1 for _, _, _, k in p)
    assert [radial(r, k) for k in range(1, 4)] == [
        2*r, 8*r*(r+2), 48*r*(r+2)*(r+4)]
    small = gram(r, a, b, c)
    big = gram(r, multiply(u, u), a, b, c)
    assert small == [[203600, 196400, 196400],
                     [196400, 210800, 203600],
                     [196400, 203600, 210800]]
    assert big == [[2, 0, 0, 0]] + [[0]+row for row in small]
    norm = ip(r, p, p)
    p3, p4 = permanent(small), permanent(big)
    gap = norm + p3 - p4
    assert (norm, p3, p4) == (49454106278400000, 49456391808000000, 98912783616000000)
    assert gap == -2285529600000 < 0
    assert gap == 288*r*r + 384*r + 80*r*scale**2 - 12*r*scale**4 + 222*scale**6
    print(f"d = {r+3}, squared norm = {norm}, per3 = {p3}, per4 = {p4}")
    print(f"left = {norm+p3}, right = {p4}, gap = {gap}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    verify()
