#!/usr/bin/env python3
"""Independent finite referee check. No Lean or solver code is imported or executed.
Enumerate ALL edge-minimal non-3-colourable subsets of G+xz and every optional
isolated vertex. Test the instructions themselves, without a twin obstruction as a filter.
From the track use python3 -B audit_support/exact.py.
"""
from pathlib import Path
from itertools import combinations,permutations,product
from functools import lru_cache
from collections import Counter
import ast,json,re
here=Path(__file__).resolve().parent
def edge(x,y):
    assert x!=y
    return (x,y) if x<y else (y,x)
def rows(n,E):
    N=[set() for _ in range(n)]
    for i,j in E:
        assert 0<=i<j<n
        N[i].add(j);N[j].add(i)
    return N
def from_tex():
    # Read the six rows with two neighbourhood columns each, independently of the paper's construction.
    table=(here/'table2.txt').read_text().splitlines()
    N={}
    for row in table:
        v,ns,w,ms=[a.strip() for a in row.replace('$','').replace('\\','').split('&')]
        N[v]=set(ns.split(','));N[w]=set(ms.split(','))
    assert len(N)==12 and sum(map(len,N.values()))==44
    for v in N:
        assert v not in N[v] and all(v in N[w] for w in N[v])
    perm={v:v for v in N}
    for i,j in [('u_0','t'),('w_1','w_4'),('u_1','u_4'),('u_2','u_3'),('w_2','w_3')]:
        perm[i],perm[j]=j,i
    assert all({perm[w] for w in N[v]}==N[perm[v]] for v in N)
    return N
def blow(N,left,right):
    labels=[v for v in sorted(N,key=lambda v:('uwct'.index(v[0]),v))
            for i in range({'u_0':left,'w_1':right}.get(v,1))]
    return len(labels),frozenset((i,j) for i,j in combinations(range(len(labels)),2) if labels[j] in N[labels[i]])
def decode(s):
    n=ord(s[0])-63
    bits=''.join(format(ord(ch)-63,'06b') for ch in s[1:])
    assert n<63 and len(bits)==6*((n*(n-1)//2+5)//6) and '1' not in bits[n*(n-1)//2:]
    return n,frozenset((i,j) for j in range(n) for i in range(j) if bits[j*(j-1)//2+i]=='1')
def dsatur(n,E,full=False):
    # Dynamic domains, choose the most constrained vertex first. In existence
    # mode only, fix a single adjacent pair to 0,1 by the S3 symmetry.
    N=rows(n,E);c=[-1]*n;D=[7]*n
    if E and not full:
        a,b=max(E,key=lambda e:(len(N[e[0]])+len(N[e[1]]),e));D[a]=1;D[b]=2
    def visit(un):
        if not un:
            assert all(c[i]!=c[j] for i,j in E)
            yield tuple(c);return
        i=min(un,key=lambda v:((0,1,1,2,1,2,2,3)[D[v]],-len(N[v]),v))
        other=un-{i}
        bits=D[i]
        while bits:
            k=bits&-bits;bits-=k;c[i]=k.bit_length()-1
            affected=[j for j in N[i]&other if D[j]&k]
            for j in affected:D[j]^=k
            if all(D[j] for j in affected):yield from visit(other)
            for j in affected:D[j]|=k
            c[i]=-1
    yield from visit(set(range(n)))
@lru_cache(12000)
def col(n,E):
    return next(dsatur(n,E),None) is not None
def distances(N,x):
    d={x:0};queue=[x]
    for u in queue:
        for v in N[u]:
            if v not in d:d[v]=d[u]+1;queue.append(v)
    return d
def mpgc(n,E,verbose=True):
    N=rows(n,E);pairs=set(combinations(range(n),2));missing=pairs-E
    complement=rows(n,missing)
    assert n>=2 and all(len(distances(complement,v))==n for v in range(n))
    assert all(not (N[a]&N[b]) for a,b in E)
    colors=list(dsatur(n,E,True));assert colors
    far=set();blocks=Counter()
    for a,b in sorted(missing):
        co=bool(N[a]&N[b]);bad=not col(n,E|{(a,b)})
        assert bad==all(c[a]==c[b] for c in colors) and (co or bad)
        blocks[co,bad]+=1
        if not co:far.update(((a,b),(b,a)))
    assert far=={(a,b) for a in range(n) for b,d in distances(N,a).items() if d>=3}
    admit=sorted((x,z) for x,z in far if len(N[x])==3)
    for x,z in admit:
        assert all(N[y]&N[z] for y in N[x])
        assert all(len({c[y] for y in N[x]})>1 for c in colors)
    if verbose:
        print('mpgc',n,len(E),'degrees',list(map(len,N)),'labelled colourings',len(colors),
              'diameters',max(max(distances(N,v).values()) for v in range(n)),max(max(distances(complement,v).values()) for v in range(n)),
              'nonedges (triangle,uncolourable)',dict(blocks),'far directed',len(far),'admissible',len(admit))
    return admit,colors,far
def minimal_sets(n,E):
    # Each recursive call considers the interval required <= B <= upper.
    # Shrink upper to ANY minimal bad M, independent of required. Every other
    # minimal bad B omits a first member of M\required. Those disjoint branches
    # exhaust the possibilities. A colourable upper bounds only colourable sets.
    def visit(upper,required):
        if col(n,upper):return
        m=upper
        for e in sorted(upper):
            if not col(n,m-{e}):m=m-{e}
        assert not col(n,m) and all(col(n,m-{e}) for e in m)
        if required<=m:yield m
        for e in sorted(m-required):
            yield from visit(upper-{e},required)
            required=required|{e}
    return list(visit(E,frozenset()))
def powerset(s):
    for k in range(len(s)+1):
        for a in combinations(sorted(s),k):yield frozenset(a)
def test(n,G,x,z,K,old,variant='actual'):
    """Accept iff the instructions can use K with this set of old vertices.
    The target is already an MPGC. We can take the seed equal to the target:
    finishing edges of any smaller seed and its saturation are all allowed
    in the final step, as the star is frozen and z never sees a leaf.
    """
    e=edge(x,z);N=rows(n,G);M=rows(n,K)
    H=K-{e};L=M[x]-{z};V=set(range(n))
    assert e in K and H<=G and L<=N[x] and len(N[x])==3
    assert not (N[z]&N[x]) and all(N[z]&N[y] for y in N[x])
    assert col(n,H) and not col(n,K)
    assert set(v for p in K for v in p)<=old<=V
    assert len(L) in (2,3)
    # Equivalent to existence of a proper coloring of K-e with w unequal to x.
    # The wrong-graph variant deliberately tests the later target instead.
    F=G if variant=='late' else H
    W={w for w in old-{x}-M[x] if not M[w]&L and col(n,F|{edge(x,w)})}
    assert variant=='late' or all(w in W for w in old if not M[w])
    if len(L)==3:
        if W:return 'H'
        new=V-old
    else:
        a,=N[x]-L
        if a in old:return 'fresh'
        if any(i in W and j in W for i,j in K):return 'W-independent'
        # A fresh vertex complete to W+x has a colour iff some colouring
        # omits a colour there. Its label n is independent of the candidate a.
        if not col(n+1,H|{(w,n) for w in W|{x}}):return 'W-two'
        if not W<=N[a]:return 'attach'
        new=V-old-{a}
    if any(not N[w]&N[x] for w in new):return 'new'
    return 'yes'
def all_certificates(n,G,admit):
    V=set(range(n));summary=Counter();cert={}
    for x,z in admit:
        added=edge(x,z);Gplus=G|{added}
        if added not in cert:
            cert[added]=minimal_sets(n,Gplus)
            assert cert[added] and len(set(cert[added]))==len(cert[added])
        reasons=Counter();late=Counter();variants=Counter()
        for K in cert[added]:
            supp={v for e in K for v in e}
            # K is 4-chromatic since adding one edge to a 3-colourable graph needs at most one new colour.
            assert added in K and not col(n,K) and all(col(n,K-{e}) for e in K)
            d=len(rows(n,K)[x]);theorem='5.3' if d==4 else '5.5'
            for extra in powerset(V-supp):
                old=supp|extra
                reason=test(n,G,x,z,K,old)
                reasons[theorem,reason]+=1
                late[theorem,test(n,G,x,z,K,old,'late')]+=1
                variants['padded' if extra else 'support']+=1
                variants['induced' if {e for e in Gplus if set(e)<=old}==K else 'noninduced']+=1
        relaxed=test(n,G,x,z,Gplus,V)
        assert relaxed=='yes'
        print('orientation',x,z,'critical edge sets',len(cert[added]),'sizes',sorted((len(k),len({v for e in k for v in e})) for k in cert[added]),
              'certificates',dict(variants),'actual',dict(reasons),'late-forcing accept',sum(v for (k,r),v in late.items() if r=='yes'),'noncritical',relaxed)
        summary.update(reasons)
    print('all oriented constructions',n,dict(summary))
    return summary,cert
def main():
    base=from_tex()
    n,G=blow(base,3,3)
    N=rows(n,G);assert n==16 and len(G)==34 and min(map(len,N))==3
    ref=here.parent/'verification/graph.txt'
    lead=json.loads(ref.read_text())
    lean=(here.parent/'Solution_Full.lean').read_text()
    masks=ast.literal_eval(re.search(r'def masks .*?:= (\[[\d, \n]+\])',lean).group(1))
    paper=(here.parent/'paper/keller.tex').read_text()
    g6=re.search(r'\\texttt\{(OFC[^}]+)\}',paper)[1].replace('\\_','_')
    assert g6==lead['graph6'] and decode(g6)==(n,G)
    assert [sorted(a) for a in N]==lead['rows']
    assert len(masks)==n and all(sum(2**v for v in N[i])==masks[i] for i in range(n))
    print('G12 source table, involution, graph6',g6,'lead rows and Lean masks agree')
    admit,cols,far=mpgc(n,G)
    assert tuple(0 if i in (3,6,14) else 1 if i in (4,7,11,13,15) else 2 for i in range(n)) in cols
    assert len(cols)==12 and len(admit)==18 and far-set(admit)=={(13,15),(15,13)}
    assert all(len([y for y in N if y==N[z]])==3 for x,z in admit)
    for x,z in admit:
        other={y for i,y in far if i==x and y!=z}
        assert len(other)==2 and all(N[y]==N[z] and len(N[y])==3 for y in other)
    summary,cert=all_certificates(n,G,admit)
    assert all(outcome!='yes' for th,outcome in summary)
    print('positive controls: unblown G12 and one duplication, distinguished orientations included')
    successes=set()
    for l,r in [(1,1),(1,2),(2,1)]:
        n,E=blow(base,l,r)
        pairs,_,far=mpgc(n,E)
        assert len(far)==2*(l*r+1)
        summary,_=all_certificates(n,E,pairs)
        successes.update(th for th,r in summary if r=='yes')
        assert any(r=='yes' for th,r in summary)
    print('successful control schemes',sorted(successes))
    print('All independent assertions passed.')
if __name__=='__main__':main()
