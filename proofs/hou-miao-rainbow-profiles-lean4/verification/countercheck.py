"""Exact finite criterion and independent controls. Standard library only."""
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from random import Random

def pop(s):
    return bin(s).count("1")

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def subsets(s):
    t=s
    while True:
        yield t
        if not t:break
        t=(t-1)&s

def entries(C, N):
    return tuple(sum((v>>i)&1 for v in C) for i in range(N))

def brute_rank(C, adj, N):
    """Index-first search, omitting or choosing an actual surviving vertex."""
    rows=tuple(sum(1<<x for x,c in enumerate(C) if c>>i&1) for i in range(N))
    @lru_cache(None)
    def best(i, free):
        if i==N or not free:return 0
        r=best(i+1,free)
        for x in bits(rows[i]&free):
            r=max(r,1+best(i+1,free & ~(adj[x]|(1<<x))))
        return r
    return best(0,(1<<len(C))-1)

def edges_to_adj(h,edges):
    adj=[0]*h
    for i,j in edges:
        assert i!=j
        adj[i]|=1<<j
        adj[j]|=1<<i
    return tuple(adj)

def cover(C,D,b):
    """Keep capacities and the inclusion-minimal outstanding demands."""
    def pairs(t):
        return tuple((u,v) for u,v in combinations(bits(t),2) if not C[u]&C[v])
    @lru_cache(None)
    def go(D,b):
        if not D:return ()
        choices=min(([(u,v) for u,v in pairs(t) if b[u]*b[v]] for t in D), key=len)
        for u,v in choices:
            r=list(b);r[u]-=1;r[v]-=1
            left=tuple(t for t in D if not (t>>u&1 and t>>v&1))
            ans=go(left,tuple(r))
            if ans is not None:return ((u,v),)+ans
        return None
    return go(tuple(t for t in D if not any(s!=t and s&t==s for s in D)),tuple(b))

def data(h,N,m):
    ts=tuple(t for t in range(1<<h) if pop(t)<=m)
    ps=tuple(p for p in range(1<<N) if N-pop(p)<m)
    return ts,ps

def atom(w,h,N,m):
    C,D=w;ts,ps=data(h,N,m)
    return (tuple(C>>i&1 for i in range(N))+tuple(D>>x&1 for x in range(h))
            +tuple(int(not D&t and bool(C&p)) for t in ts for p in ps))

def sum_columns(F,h,N,m):
    z=atom((0,0),h,N,m)
    for w in F:z=tuple(map(int.__add__,z,atom(w,h,N,m)))
    return z

def demands(C,z,N,m):
    h=len(C);ts,ps=data(h,N,m)
    for ti,t in enumerate(ts):
        if all(N-pop(p)+sum(bool(C[x]&p) for x in bits(t))+
               z[N+h+len(ps)*ti+j] >=m for j,p in enumerate(ps)):
            yield t

def lift(C,F,edges):
    h=len(C)
    cross=tuple((x,h+i) for i,(_,D) in enumerate(F) for x in bits(D))
    labels=C+tuple(c for c,_ in F)
    return labels,edges_to_adj(len(labels),tuple(edges)+cross)

def check_lift(k,n,m,N,C,F,edges):
    L,adj=lift(C,F,edges)
    assert entries(L,N)==(n,)*N
    assert all(pop(a)<=k for a in adj)
    assert all(not L[x]&L[y] for x,a in enumerate(adj) for y in bits(a))
    assert brute_rank(L,adj,N)<m

def find(k,n,m,N):
    """Bounded tests call this only for m ≤ 2. No row or graph given."""
    assert m<=N
    size=min(n*N,(m-1)*(n+k))
    stats=Counter()
    # A saturated family has |X| >= N+n-2(m-1), by the cut at empty T.
    for h in range(max(0,N+n-2*(m-1)),size-n+1):
        amax=size-h
        if k*amax<h:continue
        for C in combinations_with_replacement(range(1,1<<N),h):
            R=entries(C,N)
            if max(R)>n:continue
            stats['cores']+=1
            moves={}
            for D in range(1<<h):
                if pop(D)>k:continue
                allowed=(1<<N)-1
                for x in bits(D):allowed&=~C[x]
                for c in subsets(allowed):
                    if c:moves[atom((c,D),h,N,m)]=(c,D)
            state={atom((0,0),h,N,m):()}
            for a in range(1,amax+1):
                nxt={}
                for z,F in state.items():
                    for w,desc in moves.items():
                        if any(R[i]+z[i]+w[i]>n for i in range(N)):continue
                        if any(z[N+x]+w[N+x]>k for x in range(h)):continue
                        e=tuple(map(int.__add__,z,w))
                        if e in nxt:
                            stats['merged']+=1
                            continue
                        nxt[e]=F+(desc,)
                state=nxt
                stats['sums']+=len(nxt)
                assert stats['sums']<200000
                if a<n or k*a<h:continue
                for z,F in state.items():
                    if any(R[i]+z[i]!=n for i in range(N)):continue
                    D=tuple(demands(C,z,N,m))
                    b=[k-u for u in z[N:N+h]]
                    edges=cover(C,D,b)
                    if edges is not None:
                        check_lift(k,n,m,N,C,F,edges)
                        return True,dict(stats)
    return False,dict(stats)

def all_edge_sets(C,b):
    E=[(i,j) for i,j in combinations(range(len(C)),2) if not C[i]&C[j]]
    for s in range(1<<len(E)):
        edges=tuple(E[i] for i in bits(s))
        if all(pop(v)<=u for v,u in zip(edges_to_adj(len(C),edges),b)):
            yield edges

def small(seed=35791):
    rng=Random(seed)
    stats=Counter()
    for _ in range(480):
        h=rng.randrange(5);a=rng.randrange(1,6);N=rng.randrange(2,7);k=rng.randrange(1,5)
        m=rng.randrange(1,min(5,N)+1)
        C=tuple(rng.randrange(1,1<<N) for _ in range(h))
        b=[k]*h;F=[]
        for _ in range(a):
            c=rng.randrange(1,1<<N)
            possible=[x for x in range(h) if not C[x]&c and b[x]]
            D=0
            for x in rng.sample(possible,rng.randint(0,min(k,len(possible)))):
                D|=1<<x;b[x]-=1
            F.append((c,D))
        z=sum_columns(F,h,N,m)
        D=tuple(demands(C,z,N,m))
        assert z[:N]==entries(tuple(c for c,_ in F),N)
        assert tuple(k-i for i in z[N:N+h])==tuple(b)
        all_edges=tuple(all_edge_sets(C,b))
        found=False
        for edges in all_edges:
            L,A=lift(C,F,edges)
            hit=all(any(t>>i&1 and t>>j&1 for i,j in edges) for t in D)
            direct=brute_rank(L,A,N)<m
            assert hit==direct
            stats['rank comparisons']+=1
            stats['bad hosts']+=int(direct)
            found|=direct
        ans=cover(C,D,b)
        assert (ans is not None)==found
        if ans is not None:assert brute_rank(*lift(C,F,ans),N)<m
        stats['extension tests']+=1
        randomD=tuple(t for t in range(1<<h) if pop(t)>=2 and rng.random()<.45)
        assert (cover(C,randomD,b) is not None)==any(
            all(any(t>>i&1 and t>>j&1 for i,j in e) for t in randomD) for e in all_edges)
        stats['external demand tests']+=1
    print('seed',seed,dict(stats))

def exhaustive_cover():
    count=accepted=0
    for C in [(1,2,4),(1,1,2),(1,3,2),(3,6,5)]:
        for b in product(range(3),repeat=3):
            candidates=tuple(all_edge_sets(C,b))
            for s in range(16):
                D=tuple((3,5,6,7)[j] for j in bits(s))
                direct=any(all(any(t>>i&1 and t>>j&1 for i,j in e) for t in D) for e in candidates)
                witness=cover(C,D,b)
                assert (witness is not None)==direct
                count+=1
                if witness is not None:
                    accepted+=1
                    assert tuple(sorted(witness)) in candidates
                    assert all(any(t>>i&1 and t>>j&1 for i,j in witness) for t in D)
    print('three vertices, all nonsingleton demand systems and budgets',count,'accepted',accepted)

def controls():
    # Same incidence types, same degree 3 to the other type for every vertex.
    C=(7,)*6
    results=[]
    for links in (lambda i,j:(j-i)%6<3,lambda i,j:i//3==j//3):
        F=tuple((56,sum(1<<j for j in range(6) if links(i,j))) for i in range(6))
        L,A=lift(C,F,())
        assert entries(L,6)==(6,)*6 and all(pop(v)==3 for v in A)
        z=sum_columns(F,6,6,6);D=tuple(demands(C,z,6,6))
        r=brute_rank(L,A,6)
        results.append((r,len(D),sum(not d&7 for _,d in F)))
        assert bool(D)==(r==6)
    assert results[0][0]<6 and results[1][0]==6
    print('cubic pairs (maximum rainbow, demands, anchor vertices missing first triple)',results)
    # Two complete bipartite components, independent choices 00, 01, 10, 11.
    C=(3,)*3+(5,)*3
    F=((12,7),)*3+((10,56),)*3
    check_lift(3,6,4,4,C,F,())
    assert not tuple(demands(C,sum_columns(F,6,4,4),4,4))
    # Cyclic obstruction at n=k+2 with three copies on either side.
    C=(7,)*5
    F=tuple((56,sum(1<<((i+j)%5) for j in range(3))) for i in range(5))
    check_lift(3,5,4,6,C,F,())
    assert not tuple(demands(C,sum_columns(F,5,6,4),6,4))
    print('two-biclique and cyclic lifts checked')
    for k,n,m,N in [(3,1,1,1),(3,2,2,2),(3,2,2,3),(3,3,2,2),(3,3,2,3),(3,4,2,2)]:
        ok,stats=find(k,n,m,N)
        assert ok==(N<(m-1)*(1+k//(n-m+2))+1)
        print((k,n,m,N),'obstruction',ok,stats)

if __name__=='__main__':
    controls()
    small()
    exhaustive_cover()
    print('All checks passed')
