"""Exact controls using only Python 3.10+ and the standard library.
Run with python3 -B audit_support/independent.py. No imports from the submission.
"""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache

def subs(s):
    s=tuple(s)
    for i in range(len(s)+1):
        for t in combinations(s,i):
            yield frozenset(t)

def families(n,N):
    # Add one labelled row to the previous family, choosing old vertices and
    # freshly created ones. Quotient only the vertex names, never the indices.
    pool={()}
    for i in range(N):
        out=set()
        for masks in pool:
            for b in range(min(n,len(masks))+1):
                for reuse in combinations(range(len(masks)),b):
                    z=list(masks)+[0]*(n-b)
                    for j in reuse+tuple(range(len(masks),len(z))):z[j]+=1<<i
                    out.add(tuple(sorted(z)))
        pool=out
    return pool

def rows(masks,N):
    return tuple(frozenset(v for v,c in enumerate(masks) if c>>i&1) for i in range(N))

def polynomial(R,E):
    # Support of product_v (1 + X_v sum_{i:v in R_i} Y_i)
    # modulo Y_i^2 and X_u X_v for each edge; exponent sets represented by masks.
    adj=Counter()
    for x,y in E:
        adj[x]|=1<<y
        adj[y]|=1<<x
    terms={(0,0)}
    for v in sorted(set().union(*R)):
        colors=[1<<i for i,r in enumerate(R) if v in r]
        terms |= {(A|1<<v,B|c) for A,B in terms if not A&adj[v] for c in colors if not B&c}
    return max(B.bit_count() for A,B in terms)

# Universal test. Variables are the host edges themselves. Each injection of
# m labels into m different vertices gives a positive clause. Degree caps give
# negative clauses forbidding k+1 true incident variables. No graph-size
# reduction, split, cut, or profile is used in building or solving this CNF.
def cnf_bad(M,N,m,k,stats):
    R=rows(M,N)
    allowed=[(i,j) for i,j in combinations(range(len(M)),2) if not M[i]&M[j]]
    index={e:1<<i for i,e in enumerate(allowed)}
    clauses=set()
    for chosen in combinations(R,m):
        for pick in product(*chosen):
            if len(set(pick))<m:continue
            key=sum(index.get(e,0) for e in combinations(sorted(pick),2))
            if not key:stats['empty-clause']+=1;return None
            clauses.add(key)
    adj=[sum(w for e,w in index.items() if v in e) for v in range(len(M))]
    def solve(on,off):
        stats['DPLL']+=1
        possible=0
        for a in adj:
            r=k-(a&on).bit_count()
            if r<0:return None
            if r==0:off|=a&~on
            possible+=r
        left=[c&~off for c in clauses if not c&on]
        if not left:return on
        if 0 in left:return None
        forced=0
        for c in left:
            if not c&(c-1):forced|=c
        if forced:return solve(on|forced,off)
        freq=Counter()
        for c in left:
            while c:
                b=c&-c
                freq[b]+=1
                c-=b
        b,times=freq.most_common(1)[0]
        if (possible//2)*times<len(left):
            stats['edge-count']+=1
            return None
        a=solve(on,off|b)
        return a if a is not None else solve(on|b,off)
    result=solve(0,0)
    if result is None:return None
    edges=[e for e,b in index.items() if result&b]
    assert all(sum(v in e for e in edges)<=k for v in range(len(M)))
    assert polynomial(R,edges)<m
    return edges

def global_check():
    for k,n,m,lengths,answer in [(3,1,1,range(4),1),(3,3,1,range(3),1),
                                  (3,2,2,range(5),3),(3,3,2,range(4),3),
                                  (3,4,2,range(4),2),(4,2,2,range(5),4),
                                  (3,3,3,range(6),5)]:
        for N in lengths:
            F=families(n,N)
            counts=Counter()
            stats=Counter()
            for M in sorted(F):
                E=cnf_bad(M,N,m,k,stats)
                if E is None:continue
                counts['bad']+=1
                R=rows(M,N)
                counts['repeated']+=int(len(set(R))<N)
                counts['nonidentical-overlap']+=int(any(x!=y and x&y for x,y in combinations(R,2)))
                assert len(M)<=min(N*n,(m-1)*(n+k))
                for I in subs(range(N)):
                    if I:assert len(set().union(*(R[i] for i in I)))>=len(I)+n-m+1
            assert bool(counts['bad'])==(N<answer)
            print('CNF', (k,n,m,N),len(F),'incidence classes',dict(counts),dict(stats),flush=True)

def calc(C,A,N,m):
    # Independently translate the unpruned paper w and (5) literally.
    h=len(C)
    P=list(subs(range(N)))
    W={}; B={};D=set()
    for T in subs(range(h)):
        for J in P:
            mask=sum(1<<i for i in J)
            W[T,J]=sum(bool(c&mask) and not T.intersection(d) for c,d in A)
        B[T]=min(N-len(J)+sum(bool(C[x]&sum(1<<i for i in J)) for x in T)+W[T,J] for J in P)
        if len(T)<=m and B[T]>=m:D.add(T)
    return W,B,D

def discharge(C,D,b):
    # Test all choices of the pivot, and the antichain variant, on small systems.
    @lru_cache(None)
    def g(U,s):
        if not U:return True
        outcomes=set()
        for T in U:
            ok=False
            for x,y in combinations(T,2):
                if not (s[x] and s[y]) or C[x]&C[y]:continue
                b2=tuple(v-int(z in (x,y)) for z,v in enumerate(s))
                if g(frozenset(S for S in U if not {x,y}<=S),b2):ok=True;break
            outcomes.add(ok)
        assert len(outcomes)==1
        return outcomes.pop()
    a=g(frozenset(D),b)
    assert a==g(frozenset(t for t in D if not any(u<t for u in D)),b)
    return a

def extensions(C,A,N,k,targets,counters,force=False):
    V=C+tuple(c for c,d in A)
    h=len(C)
    R=rows(V,N)
    cross=[(x,h+i) for i,(c,d) in enumerate(A) for x in d]
    assert all(len(d)<=k for c,d in A)
    assert all(not V[x]&V[y] for x,y in cross)
    b=tuple(k-sum(x in d for c,d in A) for x in range(h))
    assert min(b,default=0)>=0
    permitted=[(x,y) for x,y in combinations(range(h),2) if not C[x]&C[y]]
    ranks=[]
    for H in subs(permitted):
        if any(sum(x in p for p in H)>b[x] for x in range(h)):continue
        ranks.append((H,polynomial(R,list(H)+cross)))
    floor=min(r for H,r in ranks)
    W,B,D=calc(C,A,N,min(targets))
    # Direct polynomial on S(T); no Hall cut is used for the control.
    for T,v in B.items():
        S=T|{h+j for j,(c,d) in enumerate(A) if not T.intersection(d)}
        assert v==polynomial(tuple(r&S for r in R),())
        counters['ranks-on-extensions']+=1
    # Check that the full uncapped table actually recovers all populated
    # columns. Double subset inversion by finite differencing.
    if not force:
        cumulative={}
        X=frozenset(range(h));L=frozenset(range(N))
        for D0 in subs(X):
            for C0 in subs(L):
                if not C0:continue
                cumulative[C0,D0]=W[X-D0,L]-W[X-D0,L-C0]
        for J in range(N+h):
            for (c,d) in cumulative:
                if J<N and J in c:cumulative[c,d]-=cumulative.get((c-{J},d),0)
                if J>=N and J-N in d:cumulative[c,d]-=cumulative[c,d-{J-N}]
        expect=Counter((frozenset(i for i in L if c>>i&1),d) for c,d in A if c)
        assert Counter({t:v for t,v in cumulative.items() if v})==expect
        counters['inversions']+=1
    for m in targets:
        D={t for t,r in B.items() if len(t)<=m and r>=m}
        for H,r in ranks:
            assert (r<m)==all(any({x,y}<=t for x,y in H) for t in D)
            counters['lifted-rank-vs-every-demand']+=1
        assert discharge(C,D,b)==(floor<m)
        for t in B:
            if len(t)>m:continue
            pruned=all(N-len(p)+sum(bool(C[x]&sum(1<<i for i in p)) for x in t)+min(m,W[t,p])>=m
                       for p in subs(range(N)) if N-len(p)<m)
            assert pruned==(t in D)
        counters['joint-realizability']+=1
        counters['empty-demand']+=int(frozenset() in D)
        counters['singleton-demand']+=int(any(len(t)==1 for t in D))
    counters['profiles']+=1
    counters['repeated-columns']+=int(len(set(A))<len(A))
    counters['empty-row']+=int(any(not r for r in R))
    counters['empty-membership']+=int(0 in V)
    counters['identical-rows']+=int(len(set(R))<N)
    return floor,len(ranks),B,D

def local_check():
    stats=Counter()
    # All indexed systems on <=4 vertices for N=3, up to relabeling inside
    # each part. Empty row, column, graph, part, isolated or unused vertex OK.
    for h in range(5):
        for C in combinations_with_replacement(range(8),h):
            atoms=[(c,d) for c in range(8) for d in subs(range(h)) if len(d)<=3 and all(not c&C[x] for x in d)]
            for a in range(5-h):
                for A in combinations_with_replacement(atoms,a):
                    if any(sum(x in d for c,d in A)>3 for x in range(h)):continue
                    extensions(C,A,3,3,(1,2,3),stats)
    print('All splits <=4 vertices with three labels k=3',dict(stats),flush=True)
    assert all(stats[t] for t in ['empty-demand','singleton-demand','empty-row','empty-membership','repeated-columns','identical-rows'])
    # Full-size equal rows. With one cross edge missing a unit of budget
    # at 0, every individual demand is possible yet all nine pairs cannot fit.
    C=(2,)*3+(4,)*3
    for cross in [False,True]:
        A=((1,frozenset([0] if cross else [])),)+( (1,frozenset()), )*2
        floor,hosts,B,D=extensions(C,A,3,3,[3],Counter(),True)
        assert all(any(not C[x]&C[y] for x,y in combinations(t,2)) for t in D)
        assert sum(len(t)==2 for t in D)==9
        assert floor==2+cross
        print('common graph stress case','cross edge',cross,'hosts',hosts,'min rank',floor,'demand pairs',9)
    C=(4,4,4)
    A=((3,frozenset()),(3,frozenset({0})),(3,frozenset({0})))
    _,_,B,D=extensions(C,A,3,3,[3],Counter(),True)
    assert B[frozenset([0,1])]==2
    print('proper Hall cut on matched-support size 3, all 3 labels touch, rank 2')

def controls():
    # Same vertex used twice would falsely allow x,x,y from three rows.
    R=({0,1,2},{0,3,4},{5,6,7}); E=list(product(range(1,5),range(5,8)))
    assert polynomial(R,E)==2
    assert all(v in row for v,row in zip([0,0,5],R))
    assert (0,5) not in E
    print('drop vertex injection: 2 -> 3, indexed rows',R)
    R=({0,1,2},)*2+({3,4,5},)*2
    assert polynomial(R,list(product(range(3),range(3,6))))==2
    print('drop label injection: 2 -> 3, two copies per shore of K3,3')
    F=({0,1,2,6,7,8},{0,1,2,9,10,11},{3,4,5,6,7,8},{3,4,5,9,10,11})
    E=[(i,j) for a in [0,6] for i in range(a,a+3) for j in range(a+3,a+6)]
    assert polynomial(F,E)==3
    assert all(polynomial(F+(r,),E)==4 for r in F)
    A=((12,frozenset(range(3))),)*3+((10,frozenset(range(3,6))),)*3
    f,total,_,D=extensions((3,3,3,5,5,5),A,4,3,[4],Counter(),True)
    assert (f,total,len(D))==(3,1,0)
    print('Hou-Miao example k=3, n=6: rank 3, repeat any row once: rank 4')
    for n,groups in [(6,False),(6,True)]:
        R=(set(range(n)),)*3+(set(range(n,n*2)),)*3
        E=[(i,n+j) for i in range(n) for j in range(n) if (i//3==j//3 if groups else (j-i)%n<3)]
        rank=polynomial(R,E)
        assert rank==(6 if groups else 4)
        A=tuple((56,frozenset(u for u,v in E if v==y)) for y in range(6,12))
        f,total,_,D=extensions((7,)*6,A,6,3,[6],Counter(),True)
        assert (f,total,len(D))==(rank,1,2 if groups else 0)
        print('regular control',groups,'rank',rank,'demands',len(D))
    # Two different column multisets whose retained cut coordinates coincide
    # under the optional |P| > N-m pruning. Both are rejected on the empty trace.
    tables=[]
    for masks in [(3,12),(5,10)]:
        columns=tuple((c,frozenset()) for c in masks)
        C=(1,2,4,8)
        W,B,D=calc(C,columns,4,2)
        assert all(len(r)==2 for r in rows(C+masks,4)) and frozenset() in D
        tables.append((W,{(t,p):v for (t,p),v in W.items() if len(t)<=2 and len(p)>2}))
    assert tables[0][0]!=tables[1][0] and tables[0][1]==tables[1][1]
    print('distinct populated multisets coincide after optional pruning, full tables differ')
    for d in range(3,8):
        t=d//2+1
        E={(u*d+i,v*d+((i+j)%d)) for u,v in combinations(range(t),2) for i in range(d) for j in (0,1)}
        assert max(sum(x in e for e in E) for x in range(t*d))<=d
        stable=[tup for tup in product(range(t),repeat=d)
                if all(tuple(sorted((u*d+i,v*d+j))) not in E for (i,u),(j,v) in combinations(enumerate(tup),2))]
        assert all(len(set(tup))==1 for tup in stable) and len(stable)==t
        print('ordered example d',d,'columns',t,'stable full traces',len(stable))
if __name__=='__main__':
    global_check()
    local_check()
    controls()
    print('All independent assertions passed.')

