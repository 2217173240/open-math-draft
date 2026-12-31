"""Direct finite counterchecks of the bridge. No classification rests on this program."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product

# A tuple of inclusive upper cones represented by bit sets.
def points(mask):
    while mask:
        t=mask & -mask
        yield t.bit_length()-1
        mask-=t

def dual(P):
    return tuple(sum(1<<x for x,row in enumerate(P) if row>>y & 1) for y in range(len(P)))

def allorders(n):
    # Natural label order is a linear extension, every finite poset has one.
    pairs=list(combinations(range(n),2))
    for z in range(1<<len(pairs)):
        up=[1<<x for x in range(n)]
        for i in points(z):
            a,b=pairs[i]
            up[a]|=1<<b
        if all(up[j] & ~u==0 for u in up for j in points(u)):
            yield tuple(up)

def join(P,Q,serial=True):
    a=len(P)
    extra=((1<<len(Q))-1)<<a if serial else 0
    return tuple(y|extra for y in P)+tuple(y<<a for y in Q)

def source(P):
    n=len(P)
    D=dual(P)
    f=Counter()
    for t in range(1<<n):
        u=d=um=dm=0
        for x in points(t):
            u|=P[x]
            d|=D[x]
            if P[x]&t==1<<x: dm|=D[x]
            if D[x]&t==1<<x: um|=P[x]
        assert (dm,um)==(d,u)
        if n<=6:
            # Independent literal interval definition for the small orders.
            inside=all(P[i]&D[j]&~t==0 for i in points(t) for j in points(t))
            assert inside==(d&u==t)
        if d&u!=t: continue
        k=bin(t).count("1")
        i,j=bin(dm).count("1"),bin(um).count("1")
        assert i+j-k==bin(d|u).count("1")<=n
        f[i,j,k]+=1
    assert f[0,0,0]==1 and f[n,n,n]==1
    return f

def recode(f):
    g=Counter({(i-k,j-k,k):v for (i,j,k),v in f.items()})
    assert Counter({(i+k,j+k,k):v for (i,j,k),v in g.items()})==f
    return g

def multiply(f,g):
    h=Counter()
    for (a,b,c),v in f.items():
        for (d,e,k),w in g.items():h[a+d,b+e,c+k]+=v*w
    return h

def check_cut(L,R,cache):
    a,b=len(L),len(R)
    n=a+b
    F=source(join(L,R))
    B=recode(F)
    assert all(i>=a or j>=b for i,j,k in B if k==1)
    mx=sum(row==1<<x for x,row in enumerate(L))
    mn=sum(row==1<<x for x,row in enumerate(dual(R)))
    assert B[a-1,b-1,2]==mx*mn
    assert Counter({(d,u-b if k else 0,k):v for (d,u,k),v in F.items() if d<=a})==cache[L]
    assert Counter({(d-a if k else 0,u,k):v for (d,u,k),v in F.items() if u<=b})==cache[R]
    assert source(join(L,R,False))==multiply(cache[L],cache[R])
    if n%2==0:
        # Check the distinct evaluation argument given in the provisional report.
        v=Q(1,n*n)
        r=n//2
        low=min(a,b)
        S=sum(c*v**(i if a<=b else j) for (i,j,k),c in B.items() if k==1 and i+j+k==r)
        W=sum(c*v**(i if a<=b else j) for (i,j,k),c in B.items() if k==2 and i+j+k==n)
        assert S*S<=n*n*v**(2*low)<=v**(low-1)<4*v**(low-1)<=4*W
    return not any(i+j+k==n and k==1 for i,j,k in B)

def antichain(n):return tuple(1<<i for i in range(n))
def chain(n):return tuple((1<<n)-(1<<i) for i in range(n))

def main():
    cache={P:source(P) for n in range(6) for P in allorders(n)}
    print("all naturally labelled orders of sizes 0..5", [sum(len(x)==n for x in cache) for n in range(6)])
    for P,F in cache.items():
        n=len(P)
        assert recode(F)[0,0,n]==1
        for a in range(1,n):
            b=n-a
            barrier=all(d>a or u>b for d,u,k in F if k==1)
            initial=all(P[x]>>a==(1<<b)-1 for x in range(a))
            ideals=sum(v for (d,u,k),v in F.items() if d==k==a)
            assert barrier==initial==(ideals==1)
    for n in range(2,7):
        tally=[check_cut(L,R,cache) for L,R in product(cache,repeat=2)
               if len(L)>0 and len(R)>0 and len(L)+len(R)==n]
        print("order",n,"cuts",len(tally),"without full singleton",sum(tally))
    one=chain(1)
    print("empty, point",source(()),source(one))
    F=source(chain(2))
    print("chain order two, incorrect d>1 filter",sorted(m for m in F if m[0]>1))
    assert set(m for m in F if m[0]>1)=={(2,2,2),(2,1,1)}
    for a,b in [(1,1),(1,3),(2,2),(3,1)]:
        B=recode(source(join(antichain(a),antichain(b))))
        print("a,b",a,b,"singleton degree n/2",[(i,j,c) for (i,j,k),c in B.items() if i+j+k==(a+b)//2 and k==1],"crossing coefficient",B[a-1,b-1,2])
    # Arbitrary non-unit, opposite-signed leading singleton coefficients.
    for A,g in [(Q(1),Q(1)),(Q(-2,3),Q(7,5)),(Q(11,2),Q(-3,7))]:
        B=1/A
        h=-B*g/A
        assert A*B==1 and A*h+B*g==0 and g*h==-(B*g)**2<0
        print("signed constant and forbidden term",A,g,B,h,"diagonal",g*h)
    # Source Figure 5. Construct actual 18-point orders and count all subsets.
    A=join(join(one,antichain(3)),chain(3),False)
    B=join(join(one,antichain(2)),join(one,join(chain(2),one,False)),False)
    def first(f,g):
        return min((k,i,j,f[i,j,k],g[i,j,k]) for i,j,k in f.keys()|g.keys() if f[i,j,k]!=g[i,j,k])
    assert first(source(A),source(B))==(2,2,3,1,2)
    C,D=chain(2),antichain(2)
    left=source(join(join(A,C),join(B,D),False))
    right=source(join(join(A,D),join(B,C),False))
    gap=first(left,right)
    assert gap==(3,10,6,38,40)
    print("order 18 first discrepancy (k,d,u,left,right)",gap)
    print("Direct closure, support, signed-factor, product and cut checks passed.")
if __name__=='__main__':main()
