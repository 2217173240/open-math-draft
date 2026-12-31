"""Exact diagnostics. Only the Python standard library is required."""
from math import comb
from random import Random

EXCESS = (2, 2, 0, 1, 0, 2)
SEED = 261242464
LIMIT = 48


def multiply_product(rho, bound):
    """Multiply actual dilated factors up to a justified cutoff."""
    assert rho[0] == 1
    g = [1] + [0] * bound
    step = 1
    while step <= bound:
        for i in range(bound, step - 1, -1):
            g[i] += sum(rho[j] * g[i - step*j]
                        for j in range(1, min(len(rho), i//step + 1)))
        step *= 2
    return g


def det(matrix):
    """Fraction-free elimination with exact-division checks and row pivoting."""
    a = [row[:] for row in matrix]
    if not a:
        return 1
    d = sign = 1
    for k in range(len(a)-1):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        if k != pivot:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        p = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                q, r = divmod(a[i][j]*p - a[i][k]*a[k][j], d)
                assert r == 0
                a[i][j] = q
        d = p
    return sign*a[-1][-1]


def hankel(g, n):
    return det([g[i+1:i+n+1] for i in range(n)])


def add(*polys):
    return [sum(p[k] for p in polys if k < len(p)) for k in range(max(map(len, polys)))]


def shift(poly, places):
    return [0]*places + poly


def basis(limit):
    # S_0, S_1, then S_{i+2} = T S_{i+1} + S_i for T = z^2+z^3.
    s, t = [], [1]
    out = [[1], [0, 1]]
    while len(out) < limit:
        for p in (add(t, s), shift(t, 1), shift(t, 2)):
            r = add(shift(p, 1), [-c for c in p])
            y = [c for x in r for c in (x, 0)][:-1]
            out.extend((y, shift(y, 1)))
        s, t = t, add(shift(t, 2), shift(t, 3), s)
    assert all(len(p) == i+1 and p[-1] == 1 for i, p in enumerate(out))
    return out[:limit]


def check_gram(g, size):
    v = basis(size)
    h = [[sum(x*g[i+j+1] for i, x in enumerate(p)) for j in range(size)] for p in v]
    gram = [[sum(x*y for x, y in zip(row, p)) for p in v] for row in h]
    assert [[x % 8 for x in row[:2]] for row in gram[:2]] == [[6, 5], [5, 4]]
    assert all(x % 2 == 0 for row in gram[2:] for x in row)
    gram = [[x//2 for x in row] for row in gram[2:]]
    a = []
    for i, u in enumerate(gram):
        row = []
        for j, w in enumerate(gram):
            correction = 2*((4*u[0]+5*u[1])*w[0]+(5*u[0]+2*u[1])*w[1])
            x = (u[2+j]-correction) % 8
            same = i//6 == j//6 and i%2 != j%2
            r = i%6+j%6
            assert x % 2 == int(same and (r == 1 or r >= 7))
            row.append(x)
        if i%6 == 0:
            assert row[i] % 4 == 2
        if i%6 == 2:
            assert row[i] == 4
            if i+1 < len(row):
                assert row[i+1] % 4 == 2
        a.append(row)
    return [det([r[:n] for r in a[:n]]) % 8 for n in range(len(a)+1)]


def check(rho):
    g = multiply_product(rho, 2*LIMIT - 1)
    assert all(x % 2 == (i+1) % 2 for i, x in enumerate(g))
    assert all((g[2*i+1]+2*g[i]) % 16 == 0 for i in range(LIMIT))
    assert all((g[2*i+2]-g[i+1]+g[i]) % 16 == 0 for i in range(LIMIT-1))
    reduced = check_gram(g, LIMIT)
    for n in range(1, LIMIT+1):
        h = hankel(g, n)
        v = n-2+EXCESS[n%6]
        assert h % (2**(v+1)) == 2**v
        if n >= 2:
            q, r = divmod(h, 2**(n-2))
            assert r == 0 and q % 8 == (7*reduced[n-2]) % 8
    print(f"degree {len(rho)-1:2}, n=1..{LIMIT}, coefficients through {2*LIMIT-1} passed")
    return g


def discovery():
    # The first binary orthogonal polynomials for the twice-differenced cross moments.
    g = multiply_product([1, -2, -1], 200)
    d = [y-x for x, y in zip(g, g[1:])]
    t = [(c-2*b+a)//2 % 2 for a, b, c in zip(d, d[1:], d[2:])]
    print("First 48 binary cross moments", "".join(map(str, t[:48])))
    for n in range(14):
        rows = [sum(t[i+j] << j for j in range(n+1)) for i in range(n)]
        for j in range(n):
            p = next((k for k in range(j,n) if rows[k] >> j & 1), None)
            if p is None:
                break
            rows[j], rows[p] = rows[p], rows[j]
            for k in range(n):
                if j != k and rows[k] >> j & 1:
                    rows[k] ^= rows[j]
        else:
            print(f"degree {n:2}, low coefficients first", "".join(str(x>>n) for x in rows)+"1")
    for i in range(4):
        v = [(c-2*b+a)//2 for a, b, c in zip(g, g[1:], g[2:])]
        seq = [sum(comb(k, j)*v[2*k+i+j] for j in range(k+1)) % 4 for k in range(44)]
        print(f"V(z^{i} T^k) mod 4", "".join(map(str, seq)))


if __name__ == "__main__":
    discovery()
    rng = Random(SEED)
    g0 = check([1, -2, -1])
    for deg in (5, 9, 13, 17, 19, 21, 23, 24, 25, 25):
        rho = [1] + [16*rng.randint(-8, 8) - 2*(i == 1) - (i == 2)
                     for i in range(1, deg+1)]
        rho[-1] = rho[-1] or -16
        assert min(rho) < 0
        g = check(rho)
        assert all((x-y) % 16 == 0 for x, y in zip(g, g0))
    weaker = [1, -2, -1] + [0]*6 + [8]
    g8 = multiply_product(weaker, 9)
    print("Outside the class, rho+8x^9, H_5 =", hankel(g8, 5))
    assert hankel(g8, 5) == 122560 == 64*1915
