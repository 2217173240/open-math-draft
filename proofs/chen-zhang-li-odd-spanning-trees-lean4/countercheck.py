"""Pure Python 3.9+. Independent tests for the marked-forest criterion."""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations as pairs_of, permutations, combinations_with_replacement
from explore import cert, masks, bits, w

def pairs(xs): return tuple(pairs_of(xs,2))
def subsets(xs):
    xs=tuple(xs)
    for n in range(len(xs)+1):
        yield from pairs_of(xs,n)
def xor(xs):
    q=0
    for x in xs:q ^= 1 << x
    return q
def bitcount(m): return bin(m).count('1')
def edge(x,y): return (min(x,y),max(x,y))
def bit(n,x,y):
    a,b=edge(x,y)
    return 1<<(a*n+b)
def mask(n,es):return sum(bit(n,*e) for e in es)

@lru_cache(None)
def odd_trees(n):
    # Each label must occur an even number of times in the Prüfer word.
    if n<2 or n%2:return ()
    rows=[]
    for half in combinations_with_replacement(range(n),n//2-1):
        for word in sorted(set(permutations(half+half))):
            degree=[1+word.count(x) for x in range(n)]
            out=0
            for y in word:
                x=degree.index(1)
                degree[x]=0;degree[y]-=1;out |= bit(n,x,y)
            out|=bit(n,*(i for i in range(n) if degree[i]==1))
            rows.append(out)
    assert len(set(rows))==len(rows)
    return tuple(rows)
def covered(n,G):
    u=0
    for T in odd_trees(n):
        if T&G==T:u|=T
    return u

def glue(comp,x,y):
    a,b=comp[x],comp[y]
    if a==b:return False
    for i,v in enumerate(comp):
        if v==b:comp[i]=a
    return True

counts=Counter()
def forests(n,E):
    for sec in subsets(E):
        comp=list(range(n))
        if not all(glue(comp,x,y) for x,y in sec):continue
        odd=xor(x for e in sec for x in e)
        ps=[[i for i in range(n) if comp[i]==j and not odd>>i&1] for j in sorted(set(comp))]
        if any(not v for v in ps):
            counts['portless forest rejected']+=1
            continue
        yield set(sec),ps

def feasible(C,deficit):
    # Degree requirement after contracting the components of the incidence forest.
    groups=set(C)
    if len(groups)==1:return not deficit
    low=0
    for g in groups:
        t=sum((deficit>>v)&1 for v,c in enumerate(C) if c==g)
        low+=t or 2
    return low%2==0 and low<=2*(len(groups)-1)

def profiles(n,k,E,e,fs):
    # Each profile gives forced incidences, one set of free ports and one parity vector.
    # The fixed mark is also checked explicitly for crossing edges.
    x,y=e;M=set()
    for I,blocks in fs:
        if y<n and e not in I:continue
        if x<n<=y and not any(x in B for B in blocks):continue
        single=tuple(sorted(B[0] for B in blocks if len(B)==1))
        multi=[B for B in blocks if len(B)>1]
        if any(len(B)>k for B in multi):continue
        for labs in product(*(permutations(range(k),len(B)) for B in multi)):
            C=list(range(k))
            fixed=tuple(sorted((i,d) for B,V in zip(multi,labs) for i,d in zip(B,V)))
            if x<n<=y and any(i==x and y-n!=d for i,d in fixed):continue
            parity=xor(d for i,d in fixed)
            if x>=n:
                assert glue(C,x-n,y-n)
                parity ^= xor((x-n,y-n))
            if not all(glue(C,V[0],v) for V in labs for v in V[1:]):
                counts['incidence cycle rejected']+=1
                continue
            for p in range(1<<k):
                if bitcount(p)>len(single) or (bitcount(p)-len(single))%2: continue
                if feasible(C,((1<<k)-1)^parity^p):M.add((fixed,single,p))
    return tuple(sorted(M))
def directed(n,k,E,e):
    """The formal directed catalogue, compressed by leaf subtrees and q parity."""
    D=tuple(range(n,n+k));N=n+k
    # Take the clique end as root for an attachment.
    r,s=e
    if r<n<=s:r,s=s,r
    options=[]
    for z in range(N):
        if z==r: opts=(r,)
        elif z==s: opts=(-1 if s<n<=r else r,)
        elif z<n: opts=(-1,)+tuple(b if a==z else a for a,b in E if z in (a,b))
        else: opts=(z,)+tuple(range(n))
        options.append(opts)
    out=set()
    for p in product(*options):
        F={c for c in D if p[c]==c and c!=r}
        O=tuple(z for z in range(n) if p[z]==-1)
        fixed={};bad=False
        if s<n<=r:fixed[s]=r-n
        for d in D:
            if p[d]>=n:continue
            z=p[d]
            if z in fixed and fixed[z]!=d-n:bad=True;break
            fixed[z]=d-n
        if bad:continue
        # All non-free static arrows must form a forest.
        C=list(range(N))
        if not all(glue(C,z,v) for z,v in enumerate(p) if z!=v and v!=-1):continue
        loads=[sum(p[z]==v for z in range(N) if z not in F) for v in range(N)]
        if any(a%2 for a in loads[:n]):continue
        nonleaf=[z for z in O if z not in fixed and any(C[z]==C[d] for d in D)]
        # Only the exits with clique descendants can concatenate fixed components.
        for labels in product(range(k),repeat=len(nonleaf)):
            pin=dict(fixed);pin.update(zip(nonleaf,labels))
            ci=C.copy()
            if not all(glue(ci,z,n+pin[z]) for z in O if z in pin):continue
            main=[d-n for d in D if ci[d]==ci[r]]
            L=tuple(z for z in O if z not in pin)
            bias=xor(d-n for d in D if loads[d]%2)^xor(pin[z] for z in O if z in pin)
            for par in range(1<<k):
                if bitcount(par)>len(L) or (bitcount(par)-len(L))%2:continue
                need=par^bias; minimum=bitcount(need)
                if minimum>len(F) or (len(F)-minimum)%2:continue
                if F and not any((need>>d)&1 or minimum<len(F) for d in main):continue
                out.add((tuple(sorted(pin.items())),L,par))
    return tuple(sorted(out))

def accepts(B,f):
    fixed,single,p=B
    return all(f[i]==d for i,d in fixed) and xor(f[i] for i in single)==p

def sum_test(n,k,e,M):
    # One failing list row or one failing colour bit per profile.
    # Use the sumset on processed rows for pruning. Collapse duplicate columns.
    x,y=e
    dom=[tuple([y-n]) if i==x and x<n<=y else tuple(range(k)) for i in range(n)]
    opts=[]
    for fixed,single,p in M:
        rows=set()
        for i,d in fixed:
            rows.add((tuple(tuple(int(i==z and v!=d) for v in ds) for z,ds in enumerate(dom)),1))
        for d in range(k):
            rows.add((tuple(tuple(int(i in single and v==d) for v in ds) for i,ds in enumerate(dom)),1-((p>>d)&1)))
        # Remove impossible rows, stop if the profile cannot fail.
        rows={r for r in rows if r[1]==0 or any(any(j) for j in r[0])}
        if not rows:return True
        opts.append(tuple(sorted(rows)))
    opts.sort(key=len)
    def search(d,columns,target):
        counts['sumset prefixes']+=1
        sums={0}
        for cs in columns:sums={a^b for a in sums for b in set(cs)}
        if target not in sums:return False
        if d==len(opts):return True
        for row,t in opts[d]:
            cols=tuple(tuple(a+(b<<d) for a,b in zip(old,r)) for old,r in zip(columns,row))
            if search(d+1,cols,target+(t<<d)):return True
        return False
    return not search(0,tuple(tuple(0 for _ in x) for x in dom),0)

def one_graph(n,k,E,full=False,symbolic=False):
    N=n+k
    fs=list(forests(n,E))
    D=pairs(range(n,N));cross=tuple(product(range(n),range(n,N)))
    allowed=E+cross+D
    allmask=mask(N,allowed)
    base=mask(N,E+D)
    families={e:profiles(n,k,E,e,fs) for e in allowed}
    directed_sets={e:directed(n,k,E,e) for e in allowed} if full else {}
    universal=allmask
    for f in product(range(k),repeat=n):
        G=base|sum(bit(N,x,n+d) for x,d in enumerate(f))
        true=covered(N,G)
        got=sum(bit(N,*e) for e in allowed if G&bit(N,*e) and any(accepts(B,f) for B in families[e]))
        assert got==true,('profile',n,k,E,f,got^true)
        if full:
            other=sum(bit(N,*e) for e in allowed if G&bit(N,*e) and any(accepts(B,f) for B in directed_sets[e]))
            assert other==true,("directed",n,k,E,f,other^true)
            counts["directed marking checks"]+=len(E)+n+len(D)
        missing=cert(n,k,E,f)
        assert G^true==mask(N,missing),('reverse',n,k,E,f,missing,G^true)
        universal &= ~(G^true)
        counts['one-neighbour graphs']+=1
        counts['internal marks']+=len(E);counts['crossing marks']+=n;counts['clique marks']+=len(D)
    if full:
        covered_all=allmask
        for A in product(range(1,1<<k),repeat=n):
            G=base|sum(bit(N,x,n+d) for x,a in enumerate(A) for d in range(k) if a>>d&1)
            covered_all &= ~(G^covered(N,G)); counts['general graphs']+=1
        assert covered_all==universal,('one-neighbour',n,k,E)
    if symbolic:
        for e in allowed:
            if e[0]>=n and e!=D[0]:continue
            if e[0]<n<=e[1] and e[1]!=n:continue
            good=sum_test(n,k,e,families[e])
            assert good==bool(universal&bit(N,*e)),('sumset',n,k,E,e)
            if full:
                assert sum_test(n,k,e,directed_sets[e])==good
                counts["directed sumset orbits"]+=1
            counts["universal orbit tests"]+=1
    if N%2==0:
        b=masks(n,E)
        a=[sum(1<<j for j in range(n) if i!=j and b[i]&b[j]) for i in range(n)]
        whole=(1<<n)-1
        expect=w(n,a,whole)<(k-2 if k>2 else 2)
        assert all(bool(universal&bit(N,*e))==expect for e in D)
        for x in range(n):
            if w(n,a,whole^(1<<x))<k-1:
                assert all(universal&bit(N,x,d) for d in range(n,N))
        for x,y in E:
            for z,t in [(x,y),(y,x)]:
                for u in bits(b[t]&~(1<<z)):
                    if w(n,a,whole^xor((x,y,u)))<k-1:assert universal&bit(N,x,y)
        counts['even-order shortcut checks']+=1
    counts['labelled pairs']+=1
    return tuple(e for e in allowed if not universal&bit(N,*e))

def budget_test():
    # Labels 0,...,k-1 and the root component -1.
    for k in range(1,6):
        D=tuple(range(k))
        for F in subsets(D):
            rest=[v for v in D if v not in F]
            for mapping in product((-1,)+F,repeat=len(rest)):
                b=dict(zip(rest,mapping));b.update((x,x) for x in F)
                attainable=set()
                for g in product(D,repeat=len(F)):
                    down=dict(zip(F,(b[d] for d in g)))
                    def reaches(x):
                        for _ in F:
                            if x==-1:return True
                            x=down[x]
                        return x==-1
                    if all(reaches(x) for x in F):attainable.add(xor(g))
                for need in range(1<<k):
                    t=bitcount(need)
                    ok=(t<=len(F) and (len(F)-t)%2==0 and
                        (not F or any(b[v]==-1 and (need>>v&1 or t<len(F)) for v in D)))
                    assert ok==(need in attainable),('budget',k,F,b,need)
                    counts['abstract budgets']+=1

def main():
    budget_test()
    print('Abstract budget check',counts['abstract budgets'],flush=True)
    for N in range(2,7):
        for n in range(N-1):
            k=N-n
            for E in subsets(pairs(range(n))):one_graph(n,k,E,True,True)
        print('All labelled pairs through order',N,dict(counts),flush=True)
    # Isolates, a triangle with tail, a shared port obstruction, and sparse six-vertex H.
    for n,k,E in [(4,4,()),(4,4,((0,1),(1,2),(2,3))),
            (4,4,((0,1),(1,2),(2,0),(0,3))), (4,4,pairs(range(4))),
            (6,2,((0,1),(1,2),(2,3),(3,4),(4,5))),
            (6,2,((0,1),(0,2),(0,3),(1,2),(1,3),(4,5))),
            (6,2,((0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(2,3)))]:
        E=tuple(sorted(edge(*e) for e in E))
        print('order 8',n,k,E,'bad labelled edges',one_graph(n,k,E),flush=True)
    diamond=((0,1),(0,2),(0,3),(1,2),(1,3))
    assert cert(4,2,diamond,(0,0,1,1))=={(0,1)}
    # Both ports in P4 going to the same colour create a cycle. Distinct
    # colours connected a second time by the marked clique edge do too.
    path=((0,1),(1,2),(2,3));fs=[(set(path),[[1,2]])]
    assert not any(accepts(B,(0,0,0,1)) for B in profiles(4,2,path,(1,2),fs))
    assert any(accepts(B,(0,0,1,1)) for B in profiles(4,2,path,(1,2),fs))
    assert not profiles(4,2,path,(4,5),fs)
    assert all((0,1) in cert(2,4,((0,1),),f) for f in product(range(4),repeat=2))
    print('Diamond 0011, P4 parallel incidences, P4 bridge versus clique mark, and K2 obstruction checked.')
    print('Totals',dict(counts))
    for E in [path,diamond,pairs(range(4))]:
        bad=one_graph(4,2,E)
        print('Four-vertex sample',E,'bad marks (clique, crossing representatives, internal)',
            (int((4,5) in bad),sum(x<4 and y==4 for x,y in bad),sum(y<4 for x,y in bad)))
if __name__=='__main__':main()
