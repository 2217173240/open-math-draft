"""Independent finite checks, stdlib only. Execute with python3 -B exact.py.

Find every possible x-multiset by reversing an injection from the columns to
the outputs. No solver routines, solver data, floating point, or decision
procedure for the conjecture are used. Independent tests below also check
the signed transfer, prefix walk and covering identities.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from fractions import Fraction as F
from math import comb, factorial
from functools import lru_cache

def enumerate_images(n, k):
    G=tuple(range(n))
    ys=list(combinations(G,k))
    # Count all column sets with their orbit sizes. Translating Y by a
    # shifts every Z by a and preserves the entire difference multiset.
    orbits=Counter(min(tuple(sorted((x-y)%n for x in Y)) for y in Y) for Y in ys)
    powtab=[(n+1)**a for a in G]  # k<=n, so no carries among occurrences
    diff=[[powtab[(z-y)%n] for z in G] for y in G]
    Xs=list(combinations_with_replacement(G,k))
    dense=defaultdict(set)
    copies=0
    for X in Xs:
        if 2*len(set(X))>n:
            dense[sum(X)%n].add(sum(powtab[x] for x in X))
            copies += int(len(set(X))<k)
    expected=sum(comb(n,r)*comb(k-1,r-1) for r in range(n//2+1,k+1))
    target=set().union(*dense.values())
    assert len(target)==expected
    bad=charged=badcharged=half=fboundary=0
    first=firstprescribed=None
    for Y,size in orbits.items():
        reached=set()
        seen=0
        for Z in ys:
            hit={sum(diff[y][z] for y,z in zip(Y,perm)) for perm in permutations(Z)}
            seen+=factorial(k)
            reached.update(hit)
            if k<n:
                feasible=dense[(sum(Z)-sum(Y))%n]
                charged+=size*len(feasible)
                miss=feasible-hit
                badcharged+=size*len(miss)
                if miss and firstprescribed is None:
                    a=min(miss)
                    firstprescribed=(tuple(v for v in G for _ in range((a//powtab[v])%(n+1))),Y,Z)
        assert seen==factorial(n)//factorial(n-k)
        if k==1: assert len(reached)==n
        if k<n:
            bad+=size*len(target-reached)
            if target-reached and first is None: first=(n,k,Y,min(target-reached))
            if n%4==0 and 2*k==n and Y==G[::2]:
                assert sum(powtab[x] for x in Y) not in reached
                fboundary+=1
            if 2*k>=n and n%2==0:
                half+=size*sum(1 for X in Xs if 2*len(set(X))==n and sum(powtab[x] for x in X) not in reached)
        else:
            if n%2==0: assert sum(powtab) not in reached
            assert all(a in dense[0] for a in target & reached)
    assert not first,first
    return Counter(dense=len(ys)*expected if k<n else 0,repeated=len(ys)*copies if k<n else 0,
                   failures=bad,exactHalfMiss=half,charged=charged,prescribedMiss=badcharged,evenExample=fboundary,
                   injections=sum(factorial(n)//factorial(n-k) for _ in orbits),
                   fullMiss=len(target-reached) if k==n else 0),firstprescribed

def exhaustive():
    total=Counter()
    prescribed=[]
    print('n   dense repeated failures exactHalfMiss charged prescribedMiss evenExample injections fullMiss')
    for n in range(2,10):
        counts=Counter()
        for k in range(1,n+1):
            tally,example=enumerate_images(n,k)
            counts.update(tally)
            if example:prescribed.append((n,k,example))
        print(n,*(counts[key] for key in 'dense repeated failures exactHalfMiss charged prescribedMiss evenExample injections fullMiss'.split()),flush=True)
        total.update(counts)
    print('Totals',dict(total))
    print('Constrained-output first examples',prescribed[:3])
    assert total['failures']==0 and total['evenExample']==2 and total['fullMiss']>0
    # Larger constrained-output examples, outside the enumeration.
    for j in range(1,61):
        m=6*j+1
        n=3*m
        X={x for x in range(n) if x%3!=2}
        Z=(X-{1})|{m+1}
        assert len(X)==len(Z)==2*m and (2*sum(X)-sum(Z))%n==0
        assert len({2*x%n for x in X})==2*m
        c=Counter(z%3 for z in Z)
        assert c[0]!=c[2]
    print('Checked 60 dense charged but impossible prescribed targets.')

def solve(matrix,rhs):
    # Direct exact elimination. Only used on tiny transfer matrices.
    a=[[F(x) for x in row]+[F(b)] for row,b in zip(matrix,rhs)]
    for i in range(len(a)):
        j=next(j for j in range(i,len(a)) if a[j][i])
        a[i],a[j]=a[j],a[i]
        a[i]=[v/a[i][i] for v in a[i]]
        for j in range(len(a)):
            if j!=i and a[j][i]: a[j]=[v-a[j][i]*w for v,w in zip(a[j],a[i])]
    return [row[-1] for row in a]

def flow(n,Y,Z,A):
    # Rebuild the signed correction by sending pairwise amounts between
    # overlapping stars, without using the displayed B or N arrays.
    G=range(n)
    k=len(Y)
    T={d:[a for a in Y if (a+d)%n in Y] for d in G}
    def Q(h):
        av={d:sum(h[u] for u in T[d])/F(len(T[d])) for d in G}
        return [sum(av[(v-u)%n]-av[(u-v)%n] for v in Y)/k for u in G]
    cols=[]
    for j in G:
        e=[int(i==j) for i in G]
        cols.append([x-y for x,y in zip(e,Q(e))])
    mat=list(zip(*cols))
    u0=min(Y)
    transfers=0
    for v0 in sorted(Y-{u0}): # a complete basis for zero-sum errors
        g=[int(u==u0)-int(u==v0) for u in G]
        h=solve(mat,g)
        assert sum(h[i] for i in Y)==0 and max(map(abs,h))<=2
        w=defaultdict(F)
        for d in G:
            for u,t in combinations(T[d],2):
                shared=[z for z in Z if (z+d)%n in Z and (z-u)%n in A and (z-t)%n in A]
                assert shared
                amount=(h[u]-h[t])/(len(shared)*k*len(T[d]))
                for z in shared:
                    # Opposite signed two-cell differences along the two rows.
                    for a,b in [(u,1),(t,-1)]:
                        w[(z-a)%n,a]+=amount*b
                        w[(z-a)%n,(a+d)%n]-=amount*b
                    transfers+=1
        for a in A: assert sum(w[a,y] for y in Y)==0
        for y in Y: assert sum(w[a,y] for a in A)==g[y]
        for z in G: assert sum(w[a,(z-a)%n] for a in A)==0
        for (a,y),v in w.items():
            if v: assert a in A and y in Y and (a+y)%n in Z
    return transfers

def test_flows():
    count=basis=transfers=0
    for n,s in [(8,1),(9,1),(10,2),(11,2),(12,2)]:
        G=set(range(n))
        for a,b in [(1,2),(2,3)]:
            Y=G-({0,a} if s==2 else {0})
            Z=G-({1,b} if s==2 else {b})
            A=G-{1,3,5}
            if 2*len(A)<=n+2*s: A.add(1)
            if 2*len(A)<=n+2*s: A.add(3)
            assert 2*len(A)>n+2*s and len(A)<=len(Y)
            for W,O,H in [(Y,Z,A),(Z,Y,{(-i)%n for i in A})]:
                transfers+=flow(n,W,O,H)
                count+=1
                basis+=len(W)-1
    print('Transfer matrices',count,'zero-sum basis vectors',basis,'signed rectangle contributions',transfers)

def test_walks():
    cases=loops=two=0
    for n in range(2,12):
        for length in (2,4,6):
            for start in product(range(1,n),repeat=length-1):
                last=(-sum(start))%n
                if not last:continue
                ds=start+(last,)
                D=0
                diff=Counter(ds)
                for i,d in enumerate(ds):
                    old=D
                    D=(D+d)%n
                    pts=[0,(-d)%n,(-D)%n]
                    edges=[(u,v) for u,v in zip(pts,pts[1:]+pts[:1]) if u!=v]
                    assert len(edges)==len(set(pts))
                    assert sorted(u for u,v in edges)==sorted(v for u,v in edges)
                    assert Counter((v-u)%n for u,v in edges)==Counter(x for x in ((-d)%n,(-old)%n,D) if x)
                    loops+=int(len(edges)==2)
                    two+=int(2*d%n==0)
                    diff.update((v-u)%n for u,v in edges)
                assert D==0 and diff[0]==0
                assert sum(diff.values())<=4*length
                assert all((count%2==0 if 2*d%n==0 else count==diff[-d%n]) for d,count in diff.items())
                cases+=1
    print('Closed nonzero difference lists',cases,'two-vertex triangles',loops,'order-two entries',two)

def test_cancel():
    # Start with arbitrary row multiplicities and independent column and
    # output sets. The surviving triple need not itself be an edge.
    n=7; G=range(n)
    trials=shared=noncells=0
    for X in combinations_with_replacement(G,4):
        for Y in combinations(G,4):
            # Delete a bank edge then an independent rounded edge.
            for i,j in [(0,1),(0,2),(1,3)]:
                for b,v in permutations(Y,2):
                    bank=(X[i]+b)%n
                    out=(X[j]+v)%n
                    if bank==out:continue
                    required=(sum(X)+sum(Y)-bank-out)%n
                    for z in G:
                        t=(required-z)%n
                        if z>=t or {z,t}&{bank,out}:continue
                        rem=[a for l,a in enumerate(X) if l!=i and l!=j]
                        cols=sorted(set(Y)-{b,v})
                        assert Counter(rem)+Counter([X[i],X[j]])==Counter(X)
                        assert (sum(rem)+sum(cols)-z-t)%n==0
                        noncells+=int((rem[0]+cols[0])%n!=z)
                        shared+=int(X[i] in rem)
                        trials+=1
    print('Residual charge trials',trials,'bank/remainder common row labels',shared,'non-edge first residual triples',noncells)
    assert shared and noncells

if __name__=='__main__':
    exhaustive()
    test_flows()
    test_cancel()
    test_walks()
