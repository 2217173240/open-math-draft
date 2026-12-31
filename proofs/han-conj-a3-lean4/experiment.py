"""Independent integer checks. The proof in Solution_Full.lean does not call this script."""

from random import Random
from probe import moments, block, detmod, valuation

EXCESS = (3, 3, 3, 2, 0, 0, 1, 1, 0, 0, 2, 3)
BASE = [1, 8, 2, 0, -1]


def leading_determinants(g, bound):
    """Fraction-free Bareiss elimination. Pivot k is the determinant of order k+1."""
    a = [[g[i+j] for j in range(bound)] for i in range(bound)]
    previous = 1
    for k in range(bound):
        pivot = a[k][k]
        assert pivot != 0, ("zero pivot", k+1)
        yield pivot
        for i in range(k+1, bound):
            row = a[i]
            for j in range(k+1, bound):
                v, remainder = divmod(pivot * row[j] - row[k] * a[k][j], previous)
                assert remainder == 0
                row[j] = v
        previous = pivot


def check_lifts():
    rng = Random(261242464)
    bound = 72
    polys = [BASE]
    for degree in range(14, 26):
        tau = [0] + [rng.randint(-7, 7) for _ in range(degree-1)] + [-rng.randint(1, 7)]
        p = [x+16*t for x,t in zip(BASE+[0]*(degree-4),tau)]
        assert p[0] == 1 and len(p) == degree+1 and p[-1] < 0
        polys.append(p)
    exact = modular = 0
    for p in polys:
        g = moments(p,2*bound)
        assert all(a%2 == (k%4 == 0) for k,a in enumerate(g))
        checks = []
        for n,det in enumerate(leading_determinants(g,bound),1):
            assert valuation(det) == n-4+EXCESS[n%12], (p,n,det)
            exact += 1
            if n < 4:
                continue
            power = 1 << (n-4)
            reduced, rem = divmod(det,power)
            assert rem == 0
            if n <= 16 or n > bound-12:
                x = detmod(block(g,n,0,4),16)
                for modulus in (2,4,8,16):
                    assert x % modulus == reduced % modulus, (n,p,modulus)
                    modular += 1
                if n>bound-12:
                    checks.append(format(x,'x'))
        print("degree %2d  leading coefficient %4d  orders 61–72 reduced mod 16   %s" %
              (len(p)-1,p[-1],''.join(checks)))
    print("%d exact determinants and %d modular comparisons passed." % (exact,modular))


def check_state():
    limit = 128
    g = moments(BASE,12*limit+40)
    m = [0]+g[::2]
    nums = [m[i+2]-2*m[i+1]+m[i] for i in range(len(m)-2)]
    assert all(x%2 == 0 for x in nums)
    nseq = [z//2 for z in nums]
    v = [0,1,2,1,0,-1,2, 0,-1,2,0,0]
    z = [1]
    for n in range(limit):
        col = [sum(c*s[i+t] for t,c in enumerate(z)) % 4
               for s,width in ((m,7),(nseq,5)) for i in range(width)]
        assert col == [(x*(2**bin(n).count("1")))%4 for x in v], (n,col)
        zz = [0]*(len(z)+6)
        for i,c in enumerate(z):
            zz[i+4] += c
            zz[i+5] += 2*c
            zz[i+6] += c
        z = [x%4 for x in zz]
    print("All 12 components of the lifted moment vector agree for n = 0,…,127.")


if __name__ == "__main__":
    check_state()
    check_lifts()
