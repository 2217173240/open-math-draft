"""Arithmetic checks for Han's conjecture 2.3. No external packages needed."""

if not __debug__:
    raise RuntimeError("Sanity checks require Python assertions to be enabled")


def product(rho, bound):
    """Truncate the exact integer Mahler product after degree bound."""
    assert rho[0] == 1
    g = [1] + [0] * bound
    step = 1
    while step <= bound:
        h = [0] * (bound + 1)
        for k, a in enumerate(rho):
            for i in range(bound + 1 - k * step):
                h[i + k * step] += a * g[i]
        g = h
        step *= 2
    return g


def linearized(bound):
    s = [0] * (bound + 1)
    step = 1
    while step <= bound:
        for k, a in [(1, 2), (3, 2), (4, 1)]:
            if k * step <= bound:
                s[k * step] += a
        step *= 2
    return s


def support(k):
    return k in (1, 2) or (k % 3 == 0 and k > 0 and bin(k // 3).count("1") == 1)


def det(a):
    """Bareiss elimination, allowing row pivots."""
    a = [row[:] for row in a]
    n = len(a)
    if not n:
        return 1
    prev, sign = 1, 1
    for k in range(n - 1):
        if not a[k][k]:
            pivot = next((i for i in range(k + 1, n) if a[i][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                v = a[i][j] * a[k][k] - a[i][k] * a[k][j]
                a[i][j], r = divmod(v, prev)
                assert r == 0
        prev = a[k][k]
    return sign * a[-1][-1]


def hankel(g, n, shift=0):
    return det([[g[i+j+shift] for j in range(n)] for i in range(n)])


def reflection(m):
    """Determinant of the zero-one support matrix by outer anti-diagonals."""
    sign = 1
    while m:
        p = 2 if m == 1 else 3 << ((2*m//3).bit_length()-1)
        r = p-m-1
        assert 0 <= r < m
        sign *= (-1)**((m-r)//2)
        m = r
    return sign


def chi(n):
    """Sign of the odd part modulo four, with chi(0) set to one."""
    if not n:
        return 1
    return 1 if (n // (n & -n)) % 4 == 1 else -1


def jacobi(n):
    """Read n in base two and return (u_n, v_n), taking v_0 = 0."""
    residue, a, b = 0, 1, 1
    for bit in bin(n)[2:]:
        parity_sign = 1 if residue % 2 == 0 else -1
        if bit == "0":
            b = parity_sign
        else:
            a = parity_sign
        residue = (2 * residue + int(bit)) % 6
    assert (residue, a, b) == (n % 6, chi(n), chi(n + 1))
    u = (1, -1, 0, -1, 1, 0)[residue]
    v = (-a, -1, b)[residue % 3] if n else 0
    return u, v


def check_moments(moments):
    """Reconstruct all moments from the Jacobi matrix by weighted walks."""
    uv = [jacobi(i) for i in range(len(moments))]
    row = [1]
    for expected in moments:
        assert row[0] == expected
        new = [0] * (len(row) + 1)
        for i, c in enumerate(row):
            u, v = uv[i]
            new[i+1] += c
            new[i] += c*u
            if i:
                new[i-1] += c*v
        row = new


def main():
    bound = 512
    s = linearized(bound)
    t = [int(support(k)) for k in range(bound + 1)]
    assert all((x + y) % 3 == 0 for x, y in zip(s, t))
    for rho in [[1, 6, 0, 6, 3], [1, -3, 0, -3, -6],
                [1, 15, -9, 6, -15, 0, 27, 0, 0, -36]]:
        g = product(rho, bound)
        assert all((x - 3*y - (i == 0)) % 9 == 0 for i, (x, y) in enumerate(zip(g, s)))
        for n in range(1, 31):
            h = hankel(g, n)
            assert (h - 3**(n-1)*hankel(s, n-1, 2)) % 3**n == 0
            assert h % 3**(n-1) == 0 and h % 3**n != 0
    for m in range(65):
        assert hankel(t, m, 2) == reflection(m)
    hs = [(-1)**m * reflection(m) for m in range(10002)]
    vs = [hs[i+1]*hs[i-1] for i in range(1, 10001)]
    assert all(v in (1, -1) and v == jacobi(i)[1] for i, v in enumerate(vs, 1))
    check_moments(t[2:])
    print("Validated coefficient reduction through degree 512, 3 lifts at n = 1..30,")
    print("reflection determinants for m = 0..64, 10000 Jacobi v signs and 511 moments.")
    print("First 32 Jacobi v signs:")
    print("".join("+" if v == 1 else "-" for v in vs[:32]))


if __name__ == "__main__":
    main()
