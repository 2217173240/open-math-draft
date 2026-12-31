#!/usr/bin/env python3
"""Independent exact checks.  Run with Python 3.9 or later, no dependencies."""
from random import Random


def coefficients(rho, bound):
    """Use the coefficient recurrence for G(x) = rho(x) G(x^2)."""
    assert rho[0] == 1
    g = [1]
    for k in range(1, bound + 1):
        g.append(sum(rho[j] * g[(k - j)//2]
                     for j in range(k % 2, min(len(rho), k + 1), 2)))
    return g


def leading_determinants(g, size):
    """Bareiss elimination returns every leading principal minor as a pivot."""
    mat = [g[i:i+size] for i in range(size)]
    prev = 1
    for k, row in enumerate(mat):
        pivot = row[k]
        yield pivot
        if not pivot:
            raise ArithmeticError("zero pivot")
        for tail in mat[k+1:]:
            x = tail[k]
            for j in range(k+1, size):
                tail[j], rem = divmod(pivot*tail[j] - x*row[j], prev)
                assert not rem
        prev = pivot


def norm(k, m):
    return min(k % m, (-k) % m)


def check(m, t, u, a, c, extra, size):
    rho = [1] + [v << (t+u+1) for v in extra]
    rho[1] += a << (t+u)
    rho[m] += c << t
    g = coefficients(rho, 2*size-2)
    for n, det in enumerate(leading_determinants(g, size), start=1):
        target = t*(n-1) + u*min(norm(n, m), norm(n-1, m))
        if det == 0 or det % (2 << target) != (1 << target):
            raise AssertionError((m, t, u, a, c, n, rho, det, target))
    return size


def main():
    rng = Random(261242464)
    examples = [(4, 1, 1, 1, 1, 70), (4, 1, 2, 1, 1, 80),
                (8, 1, 13, -3, 5, 60), (16, 8, 1, 7, -9, 55),
                (32, 2, 9, -1, -1, 99), (64, 1, 1, 1, -5, 132),
                (128, 1, 4, -7, 9, 132), (8, 21, 19, -15, -13, 32)]
    total = 0
    for m, t, u, a, c, size in examples:
        total += check(m, t, u, a, c, [0]*m, size)
    for i in range(24):
        m = 2**(2 + i%5)
        t, u = rng.randint(1, 7), rng.randint(1, 11)
        a, c = (rng.randrange(-21, 22, 2) for _ in range(2))
        noise = [rng.randint(-20, 20) for _ in range(137)]
        noise[-1] = -1
        total += check(m, t, u, a, c, noise, 72 if i%5 == 4 else 43)
    print(f"PASS: {total} exact leading Hankel determinants, "
          f"{len(examples)} trinomials and 24 perturbed polynomials of degree 137.")


if __name__ == "__main__":
    main()
