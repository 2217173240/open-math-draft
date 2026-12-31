"""Look at the reduced Gram form of the candidate, using polynomials as bitsets."""
from math import comb

RHO = [1, -1, 4, 0, -2, -2]
EXCESS = [0, 1, 0, 0, 1, 2, 1, 0]


def series(rho, N):
    g = [1]
    for j in range(1, N):
        g.append(sum(rho[k] * g[(j-k)//2] for k in range(j%2, min(j+1, len(rho)), 2)))
    return [0] + g


def moments(f):
    assert all(x % 2 for x in f[1:])
    d = [(a+b)//2 for a,b in zip(f[1:],f[2:])]
    m = [a+b for a,b in zip(d[1:],d[2:])]
    return d, m


def bits(b):
    while b:
        t = b & -b
        yield t.bit_length()-1
        b ^= t


def poly(b):
    return '+'.join('x^'+str(i) if i>1 else ('x' if i else '1') for i in bits(b)) or '0'


def solve(ms,n):
    rows = [sum((ms[i+j]&1)<<j for j in range(n+1)) for i in range(n)]
    for j in range(n):
        i = next((i for i in range(j,n) if (rows[i]>>j)&1),None)
        if i is None:
            return 0
        rows[j],rows[i] = rows[i],rows[j]
        for i in range(n):
            if i!=j and (rows[i]>>j)&1:
                rows[i] ^= rows[j]
    return (1<<n) + sum((row>>n)<<i for i,row in enumerate(rows))


def pair(m,p,q):
    return sum(m[i+j] for i in bits(p) for j in bits(q))


def schur(m,d,p,q):
    a,b=pair(d,p,1),pair(d,p,2)
    c,e=pair(d,q,1),pair(d,q,2)
    return pair(m,p,q)-2*(a*c+a*e+b*c)


def reciprocal(rho, N):
    # R(x^2)=rho(x) R(x), with exact signed integer coefficients.
    r = [1]
    for j in range(1, N):
        r.append((r[j//2] if j % 2 == 0 else 0)
                 - sum(rho[k]*r[j-k] for k in range(1, min(j+1, len(rho)))))
    assert all(a%2 == 0 for a in r[3:])
    return r, [a//2 for a in r[3:]]


def compute():
    f = series(RHO, 400)
    d,m = moments(f)
    r,b = reciprocal(RHO, 400)
    assert all((x-y)%2 == 0 for x,y in zip(b,m))
    print("R mod 8", [x%8 for x in r[:24]])
    print("b mod 4", [x%4 for x in b[:32]])
    print("order, lifted pairings mod 4, monic solution mod 2")
    for n in range(41):
        p = solve(m,n)
        if p:
            bs = [schur(m,d,p,p<<j)%4 for j in range(4)]
            print("%02d"%n,bs,poly(p))
    def test(k, j=0, sign=1):
        return sum(sign**(k-i)*comb(k,i)*b[k+i+j] for i in range(k+1))
    for sign in (-1,1):
        print("variable", "t^2+t" if sign == 1 else "t^2-t")
        for j in range(2):
            print("moments t^%d mod 4"%j, "".join(str(test(k,j,sign)%4) for k in range(64)))
    for k in range(40):
        B = lambda n: test(n,1)%2
        assert test(k)%2 == (k==0)
        assert B(2*k+1)==0 and B(2*k+2)==B(k)
        assert test(2*k+1)%4==0
        assert test(4*k+4)%4==2*B(2*k)
        assert test(4*k+6)%4==2*B(k)
    print("All exploratory identities agree with the reciprocal moments.")


if __name__ == '__main__':
    compute()
