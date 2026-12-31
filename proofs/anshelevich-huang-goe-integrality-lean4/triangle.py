"""Exact recurrence and comparison tables, with j starting at zero."""
from fractions import Fraction as Q
from math import comb, factorial


def catalan(n):
    return comb(2*n, n)//(n+1)


def factors(x):
    d, res = 2, []
    while d*d <= x:
        e = 0
        while x % d == 0:
            e += 1
            x //= d
        if e:
            res.append(str(d) if e == 1 else f"{d}^{e}")
        d += 1
    if x != 1 or not res:
        res.append(str(x))
    return "*".join(res)


def rows(N):
    p, D = [Q(1)], 1
    for n in range(1, N+1):
        if n > 1:
            D *= 2*n-1
            p = p + [Q(0)]
            p = [Q(2*(n-j), 2*n-j)*p[j-1]+Q(j+1, 2*n-1-j)*p[j]
                 for j in range(n)]
        a = [D * 2**(n-1-j) * t for j, t in enumerate(p)]
        assert all(t.denominator == 1 and t > 0 for t in a)
        assert sum(p) == 1 and sum(a) == n**n
        assert a[0] == 2**(n-1) and a[-1] == catalan(n)
        yield n, list(map(int, a))


def H(n, m):
    h, rem = divmod(factorial(2*n)*factorial(2*m),
                    2*factorial(n)*factorial(m)*factorial(n+m))
    assert rem == 0
    return h


def check_transform(n, a):
    colored = [Q(2*(2*n+1)*x, 2*n+1-j) for j, x in enumerate(a)]
    assert all(t.denominator == 1 for t in colored)
    for m in range(1, n+2):
        assert sum(x*comb(2*m+j, n+m) for j, x in enumerate(a)) == m**n*H(n, m)
        assert sum(x*(comb(2*m+j, n+m)-comb(2*m+j, n+m+1))
                   for j, x in enumerate(colored)) == m**n*H(n+1, m)
    for r in range(n):
        assert a[n-1-r] == sum(
            (-1)**(r+1-m) * (comb(n+m, r+1-m)
                              + (2*comb(n+m, r-m) if m <= r else 0))
            * m**n * H(n, m) for m in range(1, r+2))


def decorated(N):
    # Each level is constructed solely from ordered objects of the last level.
    groups = [[((1,), ())]]
    for n in range(1, N+1):
        yield list(map(len, groups))
        if n == N:
            break
        nxt = [[] for _ in range(n+1)]
        L = 2*(2*n+1)
        for j, group in enumerate(groups):
            D = 2*n+1-j
            for rank, (word, colors) in enumerate(sorted(group)):
                for c in range((-rank*L) % D, L, D):
                    for gap in range(n+1):
                        w = word[:gap]+(n+1,)+word[gap:]
                        desc = sum(u > v for u, v in zip(w, w[1:]))
                        nxt[desc].append((w, colors+(c,)))
        groups = nxt


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    assert list(decorated(6)) == [a for _, a in rows(6)]
    print("Decorated permutations enumerated independently through n=6.")

    for n, a in rows(60):
        check_transform(n, a)
        if n <= 10:
            print(n, *a)
            print("    ", *map(factors, a))
    print("All 1830 entries through n=60 pass both transforms and the closed formula.")
    for n, a in rows(10):
        print(f"\nRatios for n={n}")
        for label, denom in [
            ("binomial(2n,j)", lambda j: comb(2*n, j)),
            ("binomial(n,j)", lambda j: comb(n, j)),
            ("Catalan(n)", lambda j: catalan(n)),
            ("Narayana(n,j+1)", lambda j: comb(n,j)*comb(n,j+1)//n),
            ("Eulerian(n,j)", lambda j: sum((-1)**k*comb(n+1,k)*(j+1-k)**n
                                             for k in range(j+1))),
            ("Motzkin(j)", lambda j: sum(comb(j,2*k)*catalan(k)
                                           for k in range(j//2+1))),
            ("ballot(n,j)", lambda j: comb(n+j,j)-(comb(n+j,j-1) if j else 0)),
            ("2^(n-1-j)", lambda j: 2**(n-1-j)),
            ("2^j", lambda j: 2**j),
        ]:
            print(label, *(Q(t,denom(j)) for j,t in enumerate(a)))
