"""Deterministic exact checks for Han's conjecture E2. Python standard library only."""
import random
from itertools import permutations
from math import prod


def coefficients(rho, d):
    assert rho[0] == 1
    g = [1]
    for n in range(1, d):
        g.append(sum(rho[j] * g[(n-j)//2] for j in range(n % 2, min(n+1, len(rho)), 2)))
    return [0] + g


def sections(rho, d):
    g, step = [1] + [0]*(d-1), 1
    while step <= 2*d:
        h = g.copy()
        for j in range(1, len(rho)):
            for k in range(d-j*step):
                h[k+j*step] += g[k] * rho[j]
        if step >= d:
            assert g == h
        g, step = h, step*2
    return [0] + g


def determinants(f, size):
    # Swap the first two rows to avoid the structural zero in position (0,0).
    a = [f[i:i+size] for i in range(size)]
    a[0], a[1] = a[1], a[0]
    prev = 1
    for k in range(size):
        pivot = a[k][k]
        if k:
            yield k+1, -pivot
        assert pivot
        for i in range(k+1, size):
            for j in range(k+1, size):
                q, r = divmod(pivot*a[i][j] - a[i][k]*a[k][j], prev)
                assert r == 0
                a[i][j] = q
        prev = pivot


def v2(x):
    return (x & -x).bit_length()-1 if x else float("inf")


def leibniz(f, n):
    total = 0
    for pi in permutations(range(n)):
        inv = sum(pi[i] > pi[j] for i in range(n) for j in range(i+1, n))
        total += (-1)**inv * prod(f[i+pi[i]] for i in range(n))
    return total


def run():
    rng = random.Random(261242464)
    N = 80
    trials = 0
    residues = []
    for d in [2, 3, 5, 8, 11, 15, 18, 19, 20, 20, 20]:
        rho = [1, 3, 9] + [0]*(d-2)
        if d > 2:
            for j in range(1, d+1):
                rho[j] += 16*rng.randint(-5, 5)
            if not rho[d]:
                rho[d] = -16
        assert all((c - ([1, 3, 9][j] if j < 3 else 0)) % 16 == 0 for j, c in enumerate(rho))
        f = coefficients(rho, 2*N)
        assert f == sections(rho, 2*N)
        units = []
        for n, h in determinants(f, N):
            if n <= 5:
                assert leibniz(f, n) == h
            trials += 1
            v = v2(h)
            assert v == 2*n-4+(n%4==1)
            u = h//(2**v)
            assert u%2 == 1
            units.append(u)
        assert len(units) == N-1
        residues.append(units)
        print("rho =", rho)
        for m in [2, 4, 8]:
            print("units mod", m, "".join(str(u % m) for u in units))
    for m in (2, 4, 8):
        count = len({tuple(u % m for u in row) for row in residues})
        print("distinct signed unit strings mod", m, "=", count)
    print("verified", trials, "determinants from", len(residues), "polynomials")
    for rho in [[1, 3, 1], [1, 11, 9], [1, 3, 9, 8]]:
        for n, h in determinants(coefficients(rho, 32), 16):
            if v2(h) != 2*n-4+(n%4==1):
                assert n == 5 and h == leibniz(sections(rho, 32), n)
                assert h == { (1, 3, 1): 6912, (1, 3, 9, 8): -276736 }[tuple(rho)]
                print("mod 8 failure", rho, n, h, v2(h), "expected", 2*n-4+(n%4==1))
                break
        else:
            assert rho == [1, 11, 9]
            print("no mod 8 failure through n = 16 for", rho)


if __name__ == "__main__":
    run()
