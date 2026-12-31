"""Reproducible checks of the reduction, independent of the proof."""
from random import Random


def product_coeffs(rho, d):
    g = [1] + [0] * d
    s = 1
    while s <= d:
        for i in range(d, s - 1, -1):
            g[i] += sum(rho[j] * g[i - s*j] for j in range(1, min(i//s+1, len(rho))))
        s *= 2
    return g


def expansion(d):
    linear, pair = [0]*(d+1), [0]*(d+1)
    k = 1
    while k <= d:
        for a in (k, 2*k):
            for i in range(d+1-a):
                pair[a+i] -= linear[i]
        for a in (k, 2*k):
            if a <= d:
                linear[a] -= 1
        k *= 2
    assert all(linear[i] == -(1 if i == 1 else 2) * (i & (i-1) == 0)
               for i in range(1,d+1))
    return [linear[i] + 4*pair[i] for i in range(d+1)]


def bareiss(mat):
    a = [row[:] for row in mat]
    last = sign = 1
    if not a:
        return 1
    for k in range(len(a)-1):
        i = next((j for j in range(k,len(a)) if a[j][k]), None)
        if i is None:
            return 0
        if i != k:
            a[k], a[i] = a[i], a[k]
            sign = -sign
        p = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                v, r = divmod(a[i][j]*p - a[i][k]*a[k][j], last)
                assert r == 0
                a[i][j] = v
        last = p
    return a[-1][-1]*sign


def check_triangle(a, shift):
    # Eliminate symmetric pivots in F_2, yielding A = L L^t with L unitriangular.
    l = [[0]*len(a) for _ in a]
    for i in range(len(a)):
        for j in range(i+1):
            l[i][j] = (a[i][j] - sum(x*y for x,y in zip(l[i],l[j]))) % 2
        assert l[i][i] == 1
        for j in range(i+1):
            # Lucas parity of binom(2*i+1+shift, i-j).
            assert l[i][j] == int(((i-j) & ~(2*i+1+shift)) == 0)
    assert all((a[i][j] - sum(x*y for x,y in zip(l[i],l[j]))) % 2 == 0
               for i in range(len(l)) for j in range(len(l)))


def check(rho, limit=24):
    g = product_coeffs(rho, 4*limit+1)
    approx = expansion(len(g)-1)
    assert all((g[i] - 4*approx[i]) % 64 == 0 for i in range(1,len(g)))
    assert (g[1]+4) % 64 == 0 and all(x%8==0 for x in g[2:])
    a = [(x+4*(i==0))//8 for i,x in enumerate(g[1:])]
    for shift in (0,1):
        check_triangle([[a[2*(i+j+shift)+1] for j in range(limit)] for i in range(limit)], shift)
    for n in range(1,limit+1):
        h = [[g[i+j+1] for j in range(n)] for i in range(n)]
        r = [[x // (8 if i else 4) for x in row] for i,row in enumerate(h)]
        m = [[a[i+j] for j in range(n)] for i in range(n)]
        d, det, tail = bareiss(r), bareiss(m), bareiss([row[1:] for row in m[1:]])
        assert bareiss(h) == d*2**(3*n-1)
        assert d == 2*det-tail
        if n%2==0:
            assert det%2 and (tail + 2*(n//2%2)*det)%8==0
        else:
            assert tail%2
        assert d%(2**([1,0,2,0][n%4]+1)) == 2**[1,0,2,0][n%4]
    print(f"degree {len(rho)-1}, n=1..{limit}, through x^{len(g)-1} passed")


if __name__ == "__main__":
    g32 = product_coeffs([1,-4,-4,32], 3)
    assert g32 == [1,-4,-8,48] and g32[1]*g32[3]-g32[2]**2 == -256
    rng = Random(261242464)
    check([1,-4,-4])
    for deg in (7,12,17,19,20,20):
        lift = [1]+[64*rng.randint(-16,16) - 4*(i<=2) for i in range(1,deg+1)]
        if not lift[-1]: lift[-1] = -64
        assert lift[-1] and any(x<0 for x in lift)
        check(lift)
