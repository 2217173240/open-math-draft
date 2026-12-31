#!/usr/bin/env python3
"""Exact independent audit. Python 3.9+, stdlib only. No local inputs; run without -O.

Points and families in exhaustive() are literal sets. Compute minima directly
by the defining comparisons. Evaluate the proposed rule by *recognizing* all
pairs of ideals using every coordinate, not by building canonical children.
Table values come from an independent reversal permutation, tested separately
against the displayed recursion, brute-force overlaps and GHM's recursion.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb, isqrt

if not __debug__:
    raise SystemExit("Assertions must be enabled.")
S = frozenset
memo = lru_cache(None)

def subsets(points, k=None):
    for j in range(len(points)+1) if k is None else [k]:
        for tup in combinations(points,j):
            yield S(tup)

@memo
def cube(axes):
    return S(subsets(axes))

def neighbours(B, F):
    # Literal definition in Section 1. The two quantifiers include equality.
    D = S(p for p in B if any(p <= x for x in F))
    U = S(p for p in B if any(x <= p for x in F))
    return D, U

@memo
def table(n):
    N=2**n
    rev=[int(format(i,"0%db" % n)[::-1],2) for i in range(N)]
    # Add one point to the first binary prefix at a time. At size b in
    # the other prefix it is included exactly if its reversed rank is < b.
    t=[[0]*(N+1)]
    for rank in rev:
        t.append([old+(rank<b) for b,old in enumerate(t[-1])])
    for a,b in product(range(N+1), repeat=2):
        assert t[a][b] == t[b][a]
        if n:
            h=N//2
            prev=table(n-1)
            assert t[a][b]==prev[min(a,h)][(b+1)//2]+prev[max(0,a-h)][b//2]
        else:
            assert t[a][b] == min(a,b)
    return t

@memo
def scalar(n):
    # Bucket all labels by their capacity, sweep descending over m.
    N=2**n
    bins=[[] for _ in range(N+1)]
    for a,row in enumerate(table(n)):
        for b,overlap in enumerate(row):
            bins[a-overlap].append((N-b+overlap,(a,b)))
    costs, roots=[None]*(N+1),[None]*(N+1)
    best=N+1
    labels=set()
    for m in range(N,-1,-1):
        for p,label in bins[m]:
            if p<best:
                best,labels=p,set()
            if p==best:
                labels.add(label)
        assert labels
        costs[m],roots[m]=best,S(labels)
    return costs,roots

def split(F, i):
    return S(p for p in F if i not in p),S(p-{i} for p in F if i in p)

@memo
def accept(axes,D,V):
    # A direction-independent inverse test. Require agreement across
    # every possible choice of the next axis, all the way down.
    if not axes:
        return True
    n=len(axes)
    f=table(n-1)
    tests=[]
    for i in axes:
        a,b=split(D,i)
        c,d=split(V,i)
        tests.append(b<=a and d<=c and
                     f[len(a)][len(c)]+f[len(b)][len(d)]==table(n)[len(D)][len(V)]
                     and accept(axes-{i},a,c) and accept(axes-{i},b,d))
    assert len(set(tests))==1, (axes,D,V,tests)
    return tests[0]

def square(x):
    return x>=0 and isqrt(x)**2==x

@memo
def admissible_factors(X,upper):
    B=cube(X)
    # No complementation of a list of ideals. Enumerate each orientation.
    return S(A for A in subsets(B) if A and
             all(y in A for x in A for y in B if (x<=y if upper else y<=x)))

def products(axes, winners, phi):
    """Check every original partition and pair of factors, including empty blocks."""
    n=len(axes)
    got=[set() for _ in winners]
    B=cube(axes)
    partitions=0
    for X in B:
        Y=axes-X
        lo=admissible_factors(X,False)
        hi=admissible_factors(Y,True)
        assert {len(a) for a in lo} == set(range(1,2**len(X)+1))
        assert {len(b) for b in hi} == set(range(1,2**len(Y)+1))
        for A,C in product(lo,hi):
            partitions+=1
            F=S(x|y for x,y in product(A,C))
            m=len(F)
            assert m==len(A)*len(C)>0
            D,U=neighbours(B,F)
            assert D == S(p for p in B if p&X in A)
            assert U == S(p for p in B if p&Y in C)
            assert D&U==F
            rhs=len(A)*2**len(Y)+len(C)*2**len(X)
            assert len(D|U)+m==rhs
            assert (F in winners[m])==(rhs==phi[m]+m)
            if F in winners[m]:
                got[m].add(F)
    for m,w in enumerate(winners):
        assert bool(got[m])==(m>0 and square((phi[m]+m)**2-4*len(B)*m))
        if m and square(m*len(B)):
            assert w==got[m]
    return list(map(len,got)),partitions

def exhaustive(n):
    axes=S(range(n)); B=cube(axes); N=len(B)
    # Directly find all winners. Do not consult the classification.
    winners=[set() for _ in range(N+1)]
    phi=[N+1]*(N+1)
    closures={}
    ideals=[]
    for F in subsets(B):
        D,U=neighbours(B,F)
        if D==F: ideals.append(F)
        closures[F]=D,U
        m,c=len(F),len(D|U)
        if c<phi[m]:
            phi[m]=c
            winners[m].clear()
        if c==phi[m]: winners[m].add(F)
    assert sum(map(len,winners)) and len(closures)==2**N
    p,roots=scalar(n)
    assert p==phi
    t=table(n)
    # Check the minimum over pairs directly; invert each tree on each pair.
    seen_splits=set()
    eligible=set()
    minima=[[N+1]*(N+1) for _ in t]
    for D,V in product(ideals,repeat=2):
        a,b=len(D),len(V)
        q=len(D&V)
        minima[a][b]=min(minima[a][b],q)
        ok=accept(axes,D,V)
        assert ok==(q==t[a][b])
        if ok:
            eligible.add((D,V))
            if n:
                seen_splits.add(tuple(map(len,split(D,0)+split(V,0))))
    assert minima==t
    if n:
        assert seen_splits==all_tight(n-1)
    # Check recognition on the actual closures of *every* input, including losers.
    for F,(D,U) in closures.items():
        m=len(F)
        assert ((D,B-U) in eligible and (len(D),N-len(U)) in roots[m])==(F in winners[m])
    # Try every selection in every retained envelope. Track stricter variants
    # that would be easy to substitute incorrectly into the classification.
    outputs=[set() for _ in winners]
    exact_room=[set() for _ in winners]
    multiplicity=0
    envelope_slack=0
    for D,V in eligible:
        label=len(D),len(V)
        for m,labels in enumerate(roots):
            if label not in labels: continue
            assert len(D-V)>=m
            for F in subsets(D-V,m):
                A,C=closures[F]
                assert A|C==D|(B-V)
                outputs[m].add(F)
                multiplicity+=1
                envelope_slack+=int(A!=D or C!=B-V)
                if len(D-V)==m:
                    exact_room[m].add(F)
    assert outputs==winners
    for m,win in enumerate(winners):
        assert exact_room[m]=={F for F in win if F==closures[F][0]&closures[F][1]}
    prod,num=products(axes,winners,phi)
    print("n=%d direct=%d ideals=%d pairs=%d accepted=%d realized-splits=%d product-representations=%d" %
          (n,len(closures),len(ideals),len(ideals)**2,len(eligible),len(seen_splits),num))
    print(" Phi",phi,"\n winners",list(map(len,winners)),"\n product winners",prod)
    print(" selections",multiplicity,"different individual envelopes",envelope_slack,
          "lost at capacity=m",sum(len(w-e) for w,e in zip(winners,exact_room)))
    if n==4:
        F=S(x for x in B if not (x<={0,1} or x>={0,1}) and x!={0,2} and x!={1,3})
        assert F in winners[7] and F not in exact_room[7] and F!=set.intersection(*map(set,closures[F]))
        assert len(winners[7])==224 and prod[7]==8 and len(winners[10])==comb(16,10)
        assert (phi[7],phi[8],phi[9],prod[8],prod[9])==(15,15,15,0,6)
        print(" n=4 m=7 nonconvex",len(winners[7]-exact_room[7]),"of 224")
    assert winners[0]=={S()} and winners[N]=={B}
    assert roots[0]=={(0,N)} and roots[N]=={(N,0)}
    return phi,list(map(len,winners))

def compressed(n):
    """Exact independent count over all 2^(2^n) families via closure unions.

    Integer digits in base 2^(N+1) count families by cardinality, so carries
    are impossible. Leaving a point out keeps closure, including it takes
    union with that point's comparable neighbourhood and shifts size by one.
    """
    N=2**n
    ways={0:1}
    for i in range(N):
        C=sum(2**j for j in range(N) if i&j in (i,j))
        new=ways.copy()
        for mask,count in ways.items():
            new[mask|C]=new.get(mask|C,0)+(count<<(N+1))
        ways=new
    counts=[[0]*(N+1) for _ in range(N+1)]
    for mask,count in ways.items():
        size=bin(mask).count("1")
        for m in range(N+1):
            counts[m][size]+=count%2**(N+1)
            count>>=N+1
        assert not count
    assert [sum(row) for row in counts]==[comb(N,m) for m in range(N+1)]
    p=[next(i for i,v in enumerate(row) if v) for row in counts]
    w=[row[i] for row,i in zip(counts,p)]
    assert p==scalar(n)[0]
    if n==5:
        print("n=5 closure DP families",sum(map(sum,counts)),"distinct closures",len(ways))
        print(" Phi",p,"\n winners",w)
        # The maximal region associated to an exact winning closure C can
        # be found without any label optimization. A singleton may be used
        # precisely if all of its comparable neighbours belong to C.
        # Every m-subset of this region has closure C by direct minimality.
        axes=S(range(n))
        B=cube(axes)
        point=[S(i for i in axes if (v>>i)&1) for v in range(N)]
        roots=scalar(n)[1]
        winning_shapes=0
        for mask,poly in ways.items():
            k=bin(mask).count("1")
            sizes=[m for m,score in enumerate(p) if k==score and (poly>>(m*(N+1)))%2**(N+1)]
            if not sizes: continue
            C=S(point[v] for v in range(N) if mask>>v&1)
            D=S(x for x in B if all(y in C for y in B if y<=x))
            U=S(x for x in B if all(y in C for y in B if x<=y))
            assert D|U==C and accept(axes,D,B-U)
            for m in sizes:
                assert (len(D),N-len(U)) in roots[m]
                assert comb(len(D&U),m)==(poly>>(m*(N+1)))%2**(N+1)
                winning_shapes+=1
        print(" winning (m,closure) pairs checked via maximal regions",winning_shapes)
    return p,w

def all_tight(r):
    f,F=table(r),table(r+1)
    pairs=[(i,j) for i in range(2**r+1) for j in range(i+1)]
    valid=set()
    for (a,b),(c,d) in product(pairs,repeat=2):
        delta=f[a][c]+f[b][d]-F[a+b][c+d]
        assert delta>=0
        if delta==0: valid.add((a,b,c,d))
    return valid

def further():
    profiles=[[0,1],[0,2,2]]
    for n in range(2,10):
        N=2**n
        small=[2*p+m for m,p in enumerate(profiles[n-2])]
        profile=small+[N-max(j for j,p in enumerate(small) if p<=N-m)
                       for m in range(N//4+1,N+1)]
        profiles.append(profile)
        assert scalar(n)[0]==profile
        yes=0
        for m,p in enumerate(profile):
            if m==0: continue
            # Section 6's U, and a separate search by block sizes.
            U=min(u+N*m//u-m for u in range(1,isqrt(N*m)+1) if N*m%u==0)
            if (n,m)==(6,8):
                assert U==40
            possible=any(m%a==0 and m//a<=2**(n-i) and a*2**(n-i)+(m//a)*2**i==m+p
                         for i in range(n+1) for a in range(1,2**i+1))
            assert p<=U and (p==U)==possible==square((p+m)**2-4*N*m)
            yes+=int(possible)
        print("n=%d GHM + factor checks at all sizes, product sizes=%d" % (n,yes))
    assert profiles[6][8]==38 and (38+8)**2-4*64*8==68
    assert scalar(6)[1][8]=={(22,40),(24,42)}
    print("n=6 m=8 Phi=38 U=40 discriminant=68 roots (22,40),(24,42)")
    # Equality of section sizes alone need not give the required inclusions.
    left=S([S(),S([0])]);right=S([S(),S([1])])
    assert (2,2,0,0) in all_tight(2) and not right<=left
    assert not accept(S(range(3)),left|S(x|{2} for x in right),S())
    print("rejected an incompatible stacking of tight pairs")
    for r in (4,5):
        print("r=%d split inequalities=%d tight=%d" %
              (r,comb(2**r+2,2)**2,len(all_tight(r))))

if __name__=="__main__":
    for n in range(5):
        assert exhaustive(n)==compressed(n)
    compressed(5)
    further()
    print("All independent checks passed.")
