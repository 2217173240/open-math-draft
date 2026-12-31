"""Independent directed-rule audit. Python >=3.9, no solver imports or fixtures."""
from itertools import combinations, product, combinations_with_replacement as multisets
from collections import Counter
from functools import lru_cache
from math import prod
from datetime import datetime,timezone
def powers(a):
    a=tuple(a)
    for k in range(len(a)+1): yield from combinations(a,k)
def nb(n):return bin(n).count('1')
def det(M):
    # determinant by Laplace expansion with shared minors. Empty determinant = 1.
    @lru_cache(None)
    def at(cols):
        if not cols:return 1
        row=M[len(M)-len(cols)]
        return sum((-1)**j * row[v] * at(cols[:j]+cols[j+1:]) for j,v in enumerate(cols))
    return at(tuple(range(len(M))))
def budgets():
    # Nonroot blocks have a fixed emitting vertex. Use the directed matrix-tree
    # theorem on the contracted digraph with signed edge weights x_d for targets.
    # Walsh inversion gives exact counts for every parity vector at once.
    c=Counter()
    for k in range(1,8):
        for a in range(k+1):  # number of clique vertices in main component
            for s in range(k-a+1):
                if s==0 and a!=k or s and a==k:continue
                for cuts in combinations(range(a+1,k),max(0,s-1)):
                    bounds=(0,a)+cuts+((k,) if s else ())
                    vals=[]
                    for sign in range(1<<k):
                        weight=[1-2*((sign>>i)&1) for i in range(k)]
                        w=[sum(weight[i:j]) for i,j in zip(bounds,bounds[1:])]
                        M=[[sum(w)*(i==j)-w[j+1] for j in range(s)] for i in range(s)]
                        z=det(M)
                        assert z==(w[0]*sum(w)**(s-1) if s else 1)
                        vals.append(z)
                    step=1
                    while step<len(vals):
                        for i in range(len(vals)):
                            if not i&step:
                                x,y=vals[i],vals[i+step];vals[i]=x+y;vals[i+step]=x-y
                        step*=2
                    for v,count in enumerate(vals):
                        assert count>=0 and count%(1<<k)==0
                        N=nb(v)
                        ok=N<=s and (s-N)%2==0 and (not s or (a>0 and (N<s or bool(v&((1<<a)-1)))))
                        assert ok==(count>0),(bounds,v,count)
                        c['patterns']+=1;c['yes' if ok else 'no']+=1
                        if s==0 and ok:c['no emissions']+=1
                        if not a and s:c['no clique in root']+=1
                        if s and N==s and a and not v&((1<<a)-1):c['saturated misses root']+=1
                        if s and N==s and ok:c['saturated yes']+=1
                        if N<s and ok and not v&((1<<a)-1):c['uses slack to start']+=1
    print('Signed determinant test',dict(c))
def undirected(x,y):return tuple(sorted((x,y)))
def direct(V,G):
    # Try every edge subset of the right size, require odd degrees,
    # and search the component of 0. No parity shortcuts or contraction.
    yes=set()
    for sub in combinations(sorted(G),len(V)-1):
        if not all(sum(x in e for e in sub)%2 for x in V):continue
        active={0}
        for _ in V:
            for x,y in sub:
                if x in active or y in active:active.update([x,y])
        if len(active)==len(V):yes.update(sub)
    return yes
cnt=Counter()
def plans(k,n,H,r,s):
    # Project all realizable strict height comparisons to the exits.
    # For each exit x, guess exactly the d having h(d)<h(x), without f.
    # Its complement imposes weak inequalities h(x)<=h(d). A feasible
    # solution of these difference constraints has heights 0..|V|-1.
    V=tuple(range(n+k));D=tuple(range(k));X=V[k:];U=(1<<k)-1
    entries=set()
    for F in powers(set(D)-{r,s}):
        options=[]
        for x in V:
            if x==r or x in F: choices=[x]
            elif x==s: choices=[None] if x in X and r in D else [r]
            elif x in X: choices=[None]+[y for y in X if undirected(x,y) in H]
            else: choices=[y for y in X]
            options.append(choices)
        for p in product(*options):
            if any(sum(p[x]==v for x in V if x not in F)%2 for v in X):continue
            O=tuple(x for x in X if p[x] is None)
            fixed=[(p[x],x,1) for x in V if p[x]!=x and p[x] is not None]
            base=[U]*n
            for d in D:
                if p[d] in X: base[p[d]-k]&=1<<d
            if s in O:base[s-k]&=1<<r
            if 0 in base:continue
            fixed_bias=sum(1<<d for d in D if sum(p[x]==d for x in V if x not in F)%2)
            # Enumerate all C and all nonnegative allocations by multisets.
            static=set()
            for C in powers(set(V)-set(F)):
                if any(p[v]!=None and p[v] not in C for v in C):continue
                allowed=sum(1<<d for d in D if d in C)
                lists=tuple(b&(allowed if i+k in C and i+k in O else U) for i,b in enumerate(base))
                if 0 in lists: continue
                for targets in multisets(D,len(F)):
                    if F and not any(t in C for t in targets):continue
                    beta=fixed_bias
                    for t in targets:beta^=1<<t
                    static.add((lists,beta))
            for cuts in product(range(1,U+1),repeat=len(O)):
                constraints=fixed+[(d,x,1) if cut>>d&1 else (x,d,0) for x,cut in zip(O,cuts) for d in D]
                h=[0]*len(V)
                for _ in V:
                    changed=False
                    for lo,hi,gap in constraints:
                        if h[hi]<h[lo]+gap:h[hi]=h[lo]+gap; changed=True
                    if not changed:break
                if changed or max(h)>=len(V): continue
                for lists,beta in static:
                    A=list(lists)
                    for x,cut in zip(O,cuts):A[x-k]&=cut
                    if 0 in A:continue
                    entries.add((tuple(A),tuple(x-k for x in O),beta))
    return entries
def accepts(entry,f):
    lists,O,beta=entry
    if any(not A>>d&1 for A,d in zip(lists,f)):return False
    for i in O:beta^=1<<f[i]
    return beta==0
def sumset(k,L,entries):
    # Make all rows, including tautological ones. A row is a target bit
    # and one bit mask of contributing colors at each vertex. Repeated
    # rows need only appear once in a simultaneous system.
    n=len(L);U=(1<<k)-1
    def rows(e):
        A,O,beta=e
        for i in range(n):yield (1,tuple((U^A[i]) if j==i else 0 for j in range(n)))
        for d in range(k):yield (1-((beta>>d)&1), tuple(1<<d if j in O else 0 for j in range(n)))
    @lru_cache(None)
    def hit(system):
        cnt['sumsets']+=1
        a=list(system)
        target=sum(t<<b for b,(t,_) in enumerate(a))
        # Meet in the middle, with independent local bit-vector sets.
        sides=[{0},{0}]
        for i,domain in enumerate(L):
            cols={sum(((v[i]>>d)&1)<<b for b,(_,v) in enumerate(a)) for d in domain}
            sides[i%2]={x^y for x in sides[i%2] for y in cols}
        return any((target^x) in sides[1] for x in sides[0])
    # Build all feasible systems of row equations. Containment pruning
    # is exact: if system S is eligible at this stage, any system strictly
    # containing S leaves no more choices than S for the remaining stages.
    frontier={frozenset()}
    for B in sorted(set(frozenset(rows(e)) for e in entries),key=lambda v:(len(v),sorted(v))):
        nxt=set()
        for S in frontier:
            if S&B:nxt.add(S)
            else:
                for eq in B:
                    T=S|{eq}
                    if hit(T):nxt.add(T)
        frontier=set()
        for T in sorted(nxt,key=len):
            if not any(S<=T for S in frontier):frontier.add(T)
        if not frontier:break
    return not any(hit(S) for S in frontier)
def checking(k,n,H):
    V=tuple(range(n+k));D=tuple(range(k));X=V[k:];cl=set(combinations(D,2))
    reality={f:direct(V,cl|H|set(zip(f,X))) for f in product(D,repeat=n)}
    for x,y in sorted(cl|H|set(product(D,X))):
        for r,s in [(x,y),(y,x)]:
            typ='clique' if y<k else 'cross' if x<k else 'H'
            L=tuple((x,) if i==y and x<k else D for i in X)
            B=plans(k,n,H,r,s)
            good=True
            for f in product(*L):
                expected=(x,y) in reality[f]
                result=any(accepts(e,f) for e in B)
                assert result==expected,(k,n,H,r,s,f,expected)
                good&=result;cnt['maps']+=1
            assert sumset(k,L,B)==good,(k,n,H,r,s,good)
            cnt[typ+(' yes' if good else ' no')]+=1
            cnt['empty']+=not B;cnt['profiles']+=len(B);cnt['ordered marks']+=1
            cnt['nontrivial lists']+=sum(any(1<nb(a)<k for a in A) for A,O,beta in B)
    cnt['graphs']+=1
def abstract():
    # Every pair of profiles on two outsiders and two colors, allowing
    # arbitrary lists (including empty), all biases and every port set.
    pairs=list(product(product(range(4),repeat=2),powers(range(2)),range(4)))
    Ls=[((0,1),(0,1)),((0,),(0,1)),((0,1),(1,))]
    passed=failed=0
    for L in Ls:
        for pair in multisets(pairs,2):
            truth=all(any(accepts(e,f) for e in pair) for f in product(*L))
            assert sumset(2,L,pair)==truth
            if truth:passed+=1
            else:failed+=1
    assert not sumset(2,(),set())
    assert sumset(2,(),{((),(),0)})
    assert not sumset(2,(),{((),(),1)})
    print('Arbitrary two-profile systems',passed,failed,'empty ground and empty catalogue checked')
if __name__=='__main__':
    print(datetime.now(timezone.utc))
    budgets()
    for N in range(2,7):
        for k in range(2,N+1):
            for H in powers(combinations(range(k,N),2)):checking(k,N-k,set(H))
        print('Through order',N,dict(cnt),flush=True)
    abstract()
    print(datetime.now(timezone.utc),'PASS')
