"""Independent controls. Python 3.9+, stdlib only. No solver imports or data.
P[i] is the set of weak predecessors of element i. Every U/D below is inclusive.
Construct all posets by deleting a maximal element, not by an SP grammar.
"""
from collections import Counter, defaultdict
from itertools import combinations, product, permutations, chain
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import json
U=lambda P:frozenset(range(len(P)))
def subs(S):
    return (frozenset(c) for r in range(len(S)+1) for c in combinations(S,r))
def dual(P):
    return tuple(frozenset(j for j,t in enumerate(P) if i in t) for i in range(len(P)))
def restrict(P,seq):
    seq=tuple(seq)
    return tuple(frozenset(i for i,a in enumerate(seq) if a in P[b]) for b in seq)
def canon(P):
    """Lexicographically minimal matrix among labels sorted by invariant color.
    The permutation maps positions in the canonical matrix to actual vertices."""
    parts=defaultdict(list)
    for i,(a,b) in enumerate(zip(P,dual(P))):parts[len(a),len(b)].append(i)
    blocks=[permutations(parts[t]) for t in sorted(parts)]
    return min((tuple(int(i in P[j]) for j in seq for i in seq),seq)
               for groups in product(*blocks) for seq in [tuple(chain.from_iterable(groups))])
def check_map(P,R,m):
    assert set(m)==U(P) and set(m.values())==U(R) and len(m)==len(R)
    assert all((a in P[b])==(m[a] in R[m[b]]) for a,b in product(U(P),repeat=2))
def enlarge(previous):
    # Adjoin one maximum of its ideal (a maximal vertex globally).
    found={}
    for P in previous:
        for S in subs(U(P)):
            if all(P[x]<=S for x in S):
                R=P+(S|{len(P)},)
                k,seq=canon(R)
                R0,seq0=found.setdefault(k,(R,seq))
                check_map(R,R0,dict(zip(seq,seq0)))
    return [v[0] for v in found.values()]
def sp_by_splits(P):
    up=dual(P)
    @lru_cache(None)
    def sp(S):
        if len(S)<2:return True
        for L in subs(S):
            R=S-L
            if L and R and (all(L<=P[x] for x in R) or
                all(not ((P[x]|up[x])&L) for x in R)) and sp(L) and sp(R):return True
        return False
    return sp(U(P))
def nfree(P):
    # An induced path on four points in the undirected comparability graph
    # must alternate in orientation by transitivity, and gives precisely N.
    up=dual(P)
    return not any(sorted(len((P[i]|up[i])&S)-1 for i in S)==[1,1,2,2]
                   for S in map(frozenset,combinations(U(P),4)))
def union(sets):return frozenset().union(*sets)
def weights(P,V,C):
    minimum=[i for i in C if not (P[i]-{i})&C]
    maximum=[i for i in C if not (V[i]-{i})&C]
    D=union(P[i] for i in maximum)
    H=union(V[i] for i in minimum)
    assert D==union(P[i] for i in C) and H==union(V[i] for i in C)
    assert D&H==C
    return (len(minimum),len(maximum),len(D),len(H),len(C))
def source(P):
    V=dual(P)
    # For each interior point, forbid leaving it out while keeping
    # something on BOTH sides. No test by an ordinal operation formula.
    return Counter(weights(P,V,C) for C in subs(U(P))
                   if all(not(P[k]&C and V[k]&C) for k in U(P)-C))
def projection(f):
    out=Counter()
    for (s,t,d,u,c),v in f.items():out[d,u,c]+=v
    return out
@lru_cache(None)
def F(P):return projection(source(P))
def B(f):
    g=Counter({(d-c,u-c,c):v for (d,u,c),v in f.items()})
    assert min(min(k) for k in g)>=0
    assert {(i+c,j+c,c):v for (i,j,c),v in g.items()}==f
    return g
def mul(f,g):
    p=Counter()
    for (a,b,c),v in f.items():
        for (d,e,h),w in g.items():p[a+d,b+e,c+h]+=v*w
    return p
def monic_rem(g,f,p):
    g=list(g)
    while len(g)>=len(f):
        lead=g.pop()
        if lead:
            for i,k in enumerate(f[:-1]):
                g[len(g)-len(f)+1+i]=(g[len(g)-len(f)+1+i]-lead*k)%p
    return g
def cert(g,n):
    # Monic in Z with constant 1. Any rational multivariate factorization
    # can use monic factors over Z[X,Y] by Gauss, both of positive Z degree.
    # Thus any irreducible specialization mod p is a valid certificate.
    assert g[0,0,n]==1
    for p in (2,3,5,7,11,13):
        for x,y in product(range(p),repeat=2):
            f=[0]*(n+1)
            for (i,j,k),m in g.items():f[k]=(f[k]+m*x**i*y**j)%p
            assert f[0]==f[-1]==1
            if not any(not any(monic_rem(f,(h,)+t+(1,),p))
                       for k in range(1,n//2+1) for h in range(1,p)
                       for t in product(range(p),repeat=k-1)):
                return p,x,y,f
def inspect_order(P):
    n=len(P)
    f=F(P)
    b=B(f)
    assert f[0,0,0]==1 and max(map(sum,b))==n and f[n,n,n]==1
    assert sum(m for (d,u,k),m in f.items() if k==1)==n
    assert F(dual(P))=={(u,d,k):m for (d,u,k),m in f.items()}
    assert F(restrict(P,range(n-1,-1,-1)))==f
    cuts={}
    parallel=0
    V=dual(P)
    for L in subs(U(P)):
        R=U(P)-L
        if not L or not R:continue
        if all(L<=P[z] for z in R):
            assert len(L) not in cuts
            cuts[len(L)]=L
        if 0 in L and all(not (P[z]|V[z])&L for z in R):
            assert f==mul(F(restrict(P,L)),F(restrict(P,R)))
            parallel+=1
    for a in range(1,n):
        h=n-a
        absent=not any(i<a and j<h and k==1 for i,j,k in b)
        ideal_count=sum(v for (d,u,c),v in f.items() if c==d==a)
        assert (a in cuts)==absent==(ideal_count==1)
        if not absent:continue
        L=cuts[a]
        R=U(P)-L
        assert L=={x for x in U(P) if len(P[x])<=a}
        assert R=={x for x in U(P) if len(V[x])<=h}
        assert b[a-1,h-1,2]>0
        lo={(d,u-h,c):v for (d,u,c),v in f.items() if c and d<=a}
        hi={(d-a,u,c):v for (d,u,c),v in f.items() if c and u<=h}
        assert lo|{(0,0,0):1}==F(restrict(P,L))
        assert hi|{(0,0,0):1}==F(restrict(P,R))
    bounds=[0]+sorted(cuts)+[n]
    for i,j in zip(bounds,bounds[1:]):
        if not n:break
        block=cuts.get(j,U(P))-cuts.get(i,frozenset())
        section={(d-i,u-n+j,c):v for (d,u,c),v in f.items()
                 if i<d<=j and n-j<u<=n-i}
        assert section|{(0,0,0):1}==F(restrict(P,block))
    return len(cuts),parallel,not any(sum(m)==n and m[2]==1 for m in b)
def census():
    orders=[()]
    certificates=[]
    count=Counter()
    for n in range(8):
        if n:orders=enlarge(orders)
        assert len(orders)==[1,1,2,5,16,63,318,2045][n]
        sp_keys=set()
        all_keys=defaultdict(list)
        for P in orders:
            sp=sp_by_splits(P)
            assert sp==nfree(P)
            k,par,no_top_single=inspect_order(P)
            count['parallel_splits']+=par
            count['ordinal_cuts']+=k
            if k:
                count['cut_orders']+=1
                count['cut_nonSP']+=int(not sp)
                count['cut_orders_without_top_single']+=int(no_top_single)
                witness=cert(B(F(P)),n)
                assert witness is not None,(P,'no finite field certificate')
                certificates.append([[sorted(a) for a in P],witness])
            fk=tuple(sorted(F(P).items()))
            all_keys[fk].append(P)
            if sp:
                assert fk not in sp_keys
                sp_keys.add(fk)
        assert len(sp_keys)==[1,1,2,5,15,48,167,602][n]
        print('n, all, SP, distinct F on all, collision classes on all',n,len(orders),len(sp_keys),len(all_keys),sum(len(v)>1 for v in all_keys.values()))
    print('all cut/parallel checks',count)
    print('irreducibility certificates by prime',Counter(rec[1][0] for rec in certificates))
    Path('certificates.json').write_text(json.dumps(certificates,separators=(',',':')))
def cancellation():
    # Vectors are top-degree coefficients in ascending X order, Z power 1.
    # f = D*G, g = A*H. Free signed choices also outside the forbidden range.
    seen=positive=obscured=unequal=0
    for n in range(2,17):
        for a in range(1,n):
            b=n-a
            for r in range(1,n):
                s=n-r
                if r==s:continue
                for i in range(r):
                    j=r-1-i
                    # A summand at w forces both terms inside. Cancellation
                    # requires a term of each weight in the opposite factor.
                    h,k=a-1-i,b-1-j
                    if min(h,k)<0:continue
                    assert h+k+1==s and h<a and k<b and i<a and j<b
                    # Can the other factor supply the matching singleton
                    # needed to cancel each of the proposed top terms?
                    def can_cancel(x,y,bound):
                        return (x>=a or y>=b) or (x+y+1<=bound)
                    assert not (can_cancel(i,j,s) and can_cancel(h,k,r))
                    unequal+=1
    for r in range(1,6):
        for a in range(1,2*r):
            b=2*r-a
            I={i for i in range(r) if i<a and r-1-i<b}
            opts=[[(-k,k) for k in (-1,0,1)] if i in I else
                  list(product((-1,0,1),repeat=2)) for i in range(r)]
            for pair in product(*opts):
                seen+=1
                f,g=zip(*pair)
                if sum(f[i]*g[a-1-i] for i in I)<=0:continue
                positive+=1
                # Actual full convolution without assuming diagonal uniqueness.
                z=[sum(f[i]*g[t-i] for i in range(r) if 0<=t-i<r) for t in range(2*r-1)]
                M=[i for i in I if f[i]]
                e=min(M) if a<=b else max(M)
                assert z[2*e]==-f[e]**2<0 and min(z)<0
                obscured+=int(any(z[2*i]>=0 for i in M))
                if positive<=200 or positive%257==0:
                    for A in [Q(-11,7),Q(2,5),Q(-2),Q(1,3),Q(1)]:
                        D=1/A
                        G=[v/D for v in f]
                        H=[v/A for v in g]
                        assert A*D==1 and all(D*G[i]+A*H[i]==0 for i in I)
                        assert [sum(G[i]*H[t-i] for i in range(r) if 0<=t-i<r)
                                for t in range(2*r-1)]==z
    assert positive and obscured
    print('unequal-degree decompositions excluded, equal signed pairs, positive crossing, some nonextreme diagonal masked',unequal,seen,positive,obscured)
def from_edges(n,edges):
    D=[{i} for i in range(n)]
    for i,j in edges:D[j].add(i)
    for k in range(n):
        for j in range(n):
            if k in D[j]:D[j]|=D[k]
    return tuple(map(frozenset,D))
def boundary():
    one={(0,0,0):1}
    assert F(())==one and F((frozenset([0]),))==one|{(1,1,1):1}
    C=from_edges(2,[(0,1)])
    assert B(F(C))==one|{(0,1,1):1,(1,0,1):1,(0,0,2):1}
    print('incorrect d>1 retained on chain',sorted((d,u,k) for d,u,k in F(C) if d>1))
    fork=from_edges(3,[(0,1),(0,2)])
    assert F(fork)!=F(dual(fork))
    # Strict cones generated from extrema would already be wrong on a point.
    assert F((frozenset([0]),))!=one|{(0,0,1):1}
    # Within a single SP order, (d,u,c) need not specify the extremal
    # counts: a two-point antichain and a disjoint two-chain each give (2,2,2).
    test=source(from_edges(4,[(0,1)]))
    assert test[1,1,2,2,2]==1 and test[2,2,2,2,2]==1
    assert projection(test)[2,2,2]==2
    print('different maximal counts at (2,2,2), in K2 + E2',test[1,1,2,2,2],test[2,2,2,2,2])
    assert F(from_edges(4,[(0,1),(2,3)]))==mul(F(C),F(C))
    for a,b in [(1,1),(1,3),(2,2),(3,1),(1,7),(7,1),(4,4),(2,6),(6,2)]:
        P=from_edges(a+b,product(range(a),range(a,a+b)))
        g=B(F(P))
        assert g[a-1,b-1,2]==a*b
        print('antichain operands',a,b,'crossing',g[a-1,b-1,2],'top singles',sum(v for m,v in g.items() if m[2]==1 and sum(m)==a+b))
    diamond=from_edges(4,[(0,1),(0,2),(1,3),(2,3)])
    sample={(0,0,0,0,0):1,(1,1,4,4,4):1,(2,1,4,3,3):1,(1,2,3,4,3):1,
            (2,2,3,3,2):1,(1,1,4,2,2):2,(1,1,2,4,2):2,(1,1,4,1,1):1,
            (1,1,1,4,1):1,(1,1,2,2,1):2}
    assert source(diamond)==sample
    print('five-variable diamond equals source Example 2.3, convex sets',sum(sample.values()))
    # Figure 5 drawn by covers. Check both 18-point orders with two
    # independent convex-set enumerators, without an ordinal recurrence.
    fig=([(0,1),(0,2),(0,3),(4,5),(5,6)],[(0,1),(0,2),(3,4),(3,5),(4,6)])
    A=[from_edges(7,e) for e in fig]
    trunc=lambda f,t:{k:v for k,v in f.items() if k[-1]<=t}
    assert canon(A[0])[0]!=canon(A[1])[0] and trunc(F(A[0]),1)==trunc(F(A[1]),1)
    assert F(A[0])!=F(A[1])
    values=[]
    for flip in range(2):
        edges=[]
        for i in range(2):
            a=9*i
            edges.extend((a+x,a+y) for x,y in fig[i])
            edges.extend(product(range(a,a+7),range(a+7,a+9)))
            if i==flip:edges.append((a+7,a+8))
        P=from_edges(18,edges)
        assert all(sp_by_splits(restrict(P,r)) for r in [range(9),range(9,18)])
        assert all(not(P[i]&set(range(9))) for i in range(9,18))
        f=F(P)
        ideals=[s for s in subs(U(P)) if all(P[i]<=s for i in s)]
        seen={J-I for J in ideals for I in ideals if I<=J}
        V=dual(P)
        f2=Counter((len(union(P[i] for i in S)),len(union(V[i] for i in S)),len(S)) for S in seen)
        assert f==f2
        print('18-element order',flip,'ideals',len(ideals),'convex',len(seen),'support',len(f),'target',f[10,6,3])
        values.append(f)
    x,y=values
    assert trunc(x,2)==trunc(y,2) and (x[10,6,3],y[10,6,3])==(38,40)
    print('first discrepant layer',min(k[-1] for k in set(x)|set(y) if x[k]!=y[k]))
if __name__=='__main__':
    boundary()
    cancellation()
    census()
    print('PASS')
