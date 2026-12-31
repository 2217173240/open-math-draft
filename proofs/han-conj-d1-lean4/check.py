"""Independent exact tests of the stated theorem and the block calculation.

Python 3.9 or newer, standard library only. These tests do not enter Lean.
"""
from random import Random
from explore import data, schur

SEED = 261242464
EXCESS = (2,3,0,1,2,1,0,3)
BASE = [1,0,-3,4]


def product(c, degree):
    """Direct multiplication of all factors that can affect the truncation."""
    a = [1] + [0]*degree
    step = 1
    while step <= degree:
        b = [0]*(degree+1)
        for k, ck in enumerate(c):
            shift = k*step
            if ck and shift <= degree:
                for i in range(degree+1-shift):
                    b[i+shift] += ck*a[i]
        a = b
        step *= 2
    return a


def leading(g, n):
    """Every leading determinant of size >= 2, using integer Bareiss elimination."""
    m = [[g[i+j+1] for j in range(n)] for i in range(n)]
    assert m[0][0] == 0 and m[0][1] != 0
    m[0], m[1] = m[1], m[0]
    prev = 1
    for i in range(n):
        p = m[i][i]
        assert p != 0
        if i:
            yield -p
        for j in range(i+1,n):
            b = m[j][i]
            for k in range(i+1,n):
                x, r = divmod(p*m[j][k]-b*m[i][k],prev)
                assert r == 0
                m[j][k] = x
        prev = p


def v2(x):
    assert x
    return (x & -x).bit_length()-1


def check_lifts():
    rng = Random(SEED)
    n, degree = 36, 511
    ref = [a%64 for a in product(BASE,degree)]
    ds = list(range(4,26)) + [25]*10
    for d in ds:
        c = BASE + [0]*(d-3)
        for i in range(2,d+1):
            c[i] += 64*rng.randint(-25,25)
        if not c[d]:
            c[d] = -64
        assert min(c) < 0
        g = product(c,degree)
        assert [x%64 for x in g] == ref == data((degree-7)//2,c)[0][:degree+1]
        dets = list(leading(g,n))
        assert len(dets) == n-1
        for i,h in enumerate(dets,2):
            assert v2(h)==2*i-4+EXCESS[i%8], (c,i,h)
    print("Seed", SEED, "|",len(ds),"signed lifts | degrees 4 through 25")
    print("Product truncation through x^511 agrees with the recurrence and base modulo 64.")
    print(len(ds)*(n-1),"exact integer determinants passed for orders 2 through",n)


def check_blocks(count):
    """Build the actual monic basis from the proof, using +Q_(j-1)."""
    g,a,b = data(4*count+4)
    prev,cur = {},{0:1}
    basis = []
    for j in range(count):
        for k in range(4):
            basis.append({i+k:v for i,v in cur.items()})
        nxt = dict(prev)
        for i,v in cur.items():
            nxt[i+4] = (nxt.get(i+4,0)+v)%16
            nxt[i+2] = (nxt.get(i+2,0)-v)%16
        prev,cur = cur,{i:v for i,v in nxt.items() if v}
    def at(p,k): return sum(x*a[i+k] for i,x in p.items())
    def pair(p,q):
        raw = sum(x*y*b[i+j] for i,x in p.items() for j,y in q.items())
        return (raw-4*(at(p,0)*at(q,1)+at(p,1)*at(q,0)))%16
    mat = [[pair(p,q) for q in basis] for p in basis]
    assert all(mat[i][j]%2==int(i//4==j//4 and i%4+j%4 in (3,5))
               for i in range(4*count) for j in range(4*count))
    for j in range(count):
        s = schur([row[:4*j+4] for row in mat[:4*j+4]],4*j)
        assert s[0][1]%4 == 2*(j%2)
        assert s[1][2]%2 == 1
        if j%2:
            c = mat[4*j][:4*j]
            w = [c[i+3] if i%4==0 else 0 for i in range(4*j)]
            aw = [sum(x*y for x,y in zip(row,w)) for row in mat[:4*j]]
            assert all((x-y)%4==0 for x,y in zip(c,aw))
            assert sum(x*y for x,y in zip(w,aw))%16==8
            assert mat[4*j][4*j]==0 and s[0][0]==8
        else:
            assert s[0][0]%4==2
    print(count,"complete blocks checked, including the correction 0 -> 8 for every odd block.")


if __name__ == "__main__":
    check_lifts()
    check_blocks(32)
