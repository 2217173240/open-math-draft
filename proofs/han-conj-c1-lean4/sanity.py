#!/usr/bin/env python3
"""Check all leading minors by integer Bareiss elimination, without modular truncation."""
from itertools import product


def moments(m, t, u, a, c, extra, size):
    rho = [(1, (1 << (t + u)) * a), (m, (1 << t) * c)]
    rho += [(j, d << (t + u + 1)) for j, d in extra]
    g = [1] + [0] * (2 * size - 1)
    step = 1
    while step < len(g):
        for i in reversed(range(len(g))):
            g[i] += sum(v * g[i - j * step] for j, v in rho if j * step <= i)
        step *= 2
    return g[1:]


def leading_determinants(f):
    size = (len(f) + 1) // 2
    a = [f[i:i + size] for i in range(size)]
    previous = 1
    for k, row in enumerate(a):
        pivot = row[k]
        yield pivot
        for i in range(k + 1, size):
            for j in range(i, size):
                num = pivot * a[i][j] - a[i][k] * row[j]
                q, r = divmod(num, previous)
                if r:
                    raise ArithmeticError("non-exact Bareiss division")
                a[i][j] = a[j][i] = q
        previous = pivot


def main():
    count = cross = 0
    for m, t, u in product((3, 4, 8, 16, 2, 1, 32), (1, 2, 3), (2, 3, 4, 1)):
        for a, c, extra in [(1, 1, []), (-3, 5, [(3, 1)]),
                            (5, -7, [(1, -1), (m, 3), (2*m+1, -3), (19, 1)])]:
            f = moments(m, t, u, a, c, extra, 40)
            for n, det in enumerate(leading_determinants(f), 1):
                e = t*n + u*min(n % m, (-n) % m)
                if det % (2 << e) != 1 << e:
                    raise AssertionError((m, t, u, a, c, extra, n, det, e))
                count += 1
            if t < u and 3*m <= len(f) and m >= 2 and not extra:
                # At degree 3m the product of the two first m-terms is visible.
                if (f[3*m-1] // (1 << t)) % (1 << (u+1)) != 1 << t:
                    raise AssertionError(("cross term", m, t, u))
                cross += 1
    print(f"{count} exact determinants checked, {cross} visible cross terms checked")


if __name__ == "__main__":
    main()
