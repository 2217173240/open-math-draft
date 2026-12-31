"""Independent finite sanity checks. The unbounded result is proved in Lean."""
from math import prod
from itertools import permutations
from random import Random
from explore import RHO, EXCESS, series, reciprocal


def direct_product(rho, cap):
    a = [1] + [0]*(cap-1)
    step = 1
    while step <= 2*cap:
        b = a.copy()
        for j,c in enumerate(rho[1:],1):
            for k in range(cap-step*j):
                b[k+step*j] += a[k]*c
        if step >= cap:
            assert a == b
        a,step = b,step*2
    return [0]+a


def leading(f, size, shift=False):
    # Fraction-free elimination. Swapping rows 0, 1 changes every
    # leading determinant of order >= 2 by the same sign.
    a = [f[i:i+size] for i in range(size)]
    if shift:
        a[0],a[1] = a[1],a[0]
    prev = 1
    for k in range(size):
        pivot = a[k][k]
        assert pivot != 0
        if not shift or k:
            yield -pivot if shift else pivot
        for i in range(k+1,size):
            for j in range(k+1,size):
                q,r = divmod(pivot*a[i][j]-a[i][k]*a[k][j],prev)
                assert r == 0
                a[i][j] = q
        prev = pivot


def leibniz(f,n):
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
               * prod(f[i+p[i]] for i in range(n)) for p in permutations(range(n)))


def run():
    seed, nmax = 261242464, 64
    rng = Random(seed)
    print("seed",seed,"maximum order",nmax)
    norm_strings = []
    vals = []
    for degree in [5,8,10,12,15,17,20,21,22,23,24,25,25,25,25,25]:
        rho = RHO + [0]*(degree-5)
        if degree != 5:
            for j in range(1,degree+1):
                rho[j] += 8*rng.randint(-6,6)
            rho[-1] = -8*rng.randint(1,6)
        assert rho[0] == 1 and rho[-1] < 0 and len(rho) == degree+1
        assert all((x-(RHO[j] if j < len(RHO) else 0))%8==0 for j,x in enumerate(rho))
        f = series(rho,2*nmax)
        assert all(c%2==1 for c in f[1:])
        assert f == direct_product(rho,2*nmax)
        r,b = reciprocal(rho,2*nmax)
        assert all(sum(f[k+1]*r[j-k] for k in range(j+1)) == (j==0) for j in range(len(r)))
        original = list(leading(f,nmax,True))
        reduced = [1]+list(leading(b,nmax-2))
        assert len(original) == len(reduced) == nmax-1
        for m,(det,detb) in enumerate(zip(original,reduced)):
            n = m+2
            assert det == -(-2)**m*detb
            if n <= 5:
                assert det == leibniz(f,n)
            assert (abs(det)&-abs(det)) == 2**(m+EXCESS[n%8])
            vals.append(n)
        norm_strings.append("".join(str((v//2**m)%8) for m,v in enumerate(original)))
        print("rho",rho)
        print("H_n / 2^(n-2) mod 8 from n=2",norm_strings[-1])
    assert len(vals)==16*(nmax-1)
    assert len({tuple(int(x)%4 for x in row) for row in norm_strings}) == 1
    print("distinct normalized mod 8 strings",len(set(norm_strings)))
    print("PASS",len(vals),"exact Hankel determinants from",len(norm_strings),"polynomials")
    print("PASS direct products, reciprocal grafts, small permutation sums and all excesses")


if __name__ == '__main__':
    run()
