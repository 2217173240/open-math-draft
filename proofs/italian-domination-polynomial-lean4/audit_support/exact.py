"""Independent referee computation. Python >= 3.10, standard library, no external atlas.
Run in audit_support. The only inputs are the printed TeX and the source Lean file as text.
The k-th bit of a truth table represents the base-3 word k, vertex 0 least significant.
"""
from itertools import combinations,permutations,product
from collections import Counter,defaultdict
from functools import cache
from pathlib import Path
from math import comb
import re,sys
assert __debug__ and sys.version_info>=(3,10)
tex=Path('../paper/italian.tex').read_text()
lean=Path('../Solution_Full.lean').read_text()
def graph(n,edges):
    G=[set() for _ in range(n)]
    for u,v in edges:
        assert u!=v and v not in G[u] and 0<=min(u,v)<=max(u,v)<n
        G[u].add(v);G[v].add(u)
    return tuple(frozenset(x) for x in G)
def complement(G):
    return tuple(frozenset(range(len(G)))-row-{v} for v,row in enumerate(G))

@cache
def ternary(n):
    # 3^n columns. For each vertex find bitsets of positive values and of twos.
    # The integer geometric series repeats one block at each power of three.
    all_words=(1<<3**n)-1
    pos=[]; two=[]; buckets=[1]
    for v in range(n):
        stride=3**v
        w=all_words//((1<<(3*stride))-1)*((1<<stride)-1)
        pos.append((w<<stride)|(w<<(2*stride)));two.append(w<<(2*stride))
        b=[0]*(len(buckets)+2)
        for i,z in enumerate(buckets):
            for j in range(3): b[i+j]|=z<<(stride*j)
        buckets=b
    assert sum(buckets)==all_words and sum(z.bit_count() for z in buckets)==3**n
    return all_words,pos,two,buckets
def italian(G):
    # Valid at v iff v positive or some neighbour is two or at least two are positive.
    ok,pos,two,buckets=ternary(len(G))
    for v,adj in enumerate(G):
        anypos=0; good=pos[v]
        for j in adj:
            good|=two[j]|(pos[j]&anypos)
            anypos|=pos[j]
        ok&=good
    return tuple((ok&z).bit_count() for z in buckets)
def straight(G):
    hist=Counter()
    for f in product(range(3),repeat=len(G)):
        if all(f[v] or sum(f[u] for u in N)>=2 for v,N in enumerate(G)):hist[sum(f)]+=1
    return tuple(hist[j] for j in range(2*len(G)+1))

@cache
def subsets(n):
    return [(frozenset(S),s) for s in range(n+1) for S in combinations(range(n),s)]
def profile(G):
    # A mark is detected by losing an OUTSIDE vertex from the closed cover on deletion.
    n=len(G);vset=frozenset(range(n));miss={frozenset():vset};D=[0]*(n+1);F=Counter()
    for S,s in subsets(n):
        if s:
            v=next(iter(S))
            miss[S]=miss[S-{v}]-G[v]-{v}
        if miss[S]:continue
        D[s]+=1
        m=sum(bool(miss[S-{u}]-{u}) for u in S)
        F[s-m,m]+=1
        assert s+m<=n
    return F,tuple(D)
def image(F,n):
    # Direct repeated convolution of each cell, no use of the Italian test.
    c=[0]*(2*n+1)
    for (a,b),v in F.items():
        term=[v]
        for _ in range(a): term=[x+y for x,y in zip([0]+term,term+[0])]
        for j,z in enumerate(term): c[2*b+a+j]+=z
    return tuple(c)
def diff(F,H):
    keys=F.keys()|H.keys()
    return {(a,b):F.get((a,b),0)-H.get((a,b),0) for a,b in keys if F.get((a,b),0)!=H.get((a,b),0)}
def divW(F): # divide in the other variable by W²-(1+2U)W+U²
    g=Counter(F);q={}
    for j in range(max([b for a,b in g]+[0]),1,-1):
        for a,b in list(g):
            if j!=b:continue
            c=g.pop((a,b))
            if c:
                q[a,b-2]=c
                g[a,b-1]+=c;g[a+1,b-1]+=2*c;g[a+2,b-2]-=c
    return tuple(sorted((a,b,c) for (a,b),c in g.items() if c)),q
def lift(F,H,n):
    T=diff(F,H);r,q=divW(T);assert not r
    J=Counter(F);K=Counter(H)
    for (a,b),c in q.items():
        assert a+2*b<=n-4
        l,r=(J,K) if c>0 else (K,J)
        l[a+1,b+1]+=2*abs(c);l[a,b+1]+=abs(c)
        r[a+2,b]+=abs(c);r[a,b+2]+=abs(c)
    assert J==K and all(x>=0 for x in J.values()) and all(a+2*b<=n for a,b in J)
    return q

def examples():
    data={};masses=[]
    for name,line in re.findall(r'^([ABCD]) & ((?:\d\d ){10,}\d\d)',tex,re.M):
        G=graph(9,[tuple(map(int,p)) for p in line.split()])
        I=italian(G);F,D=profile(G)
        assert I==straight(G)==image(F,9)
        d=tuple(sum(1 for S in combinations(range(9),s) if all(v in S or G[v].intersection(S) for v in range(9))) for s in range(10))
        assert d==D
        data[name]=F,D,I
        print(name,'D',D,'I',I,'valid',sum(I),'F',sorted(F.items()))
        if name in 'AB':
            row=[sum(2**j for j in adj) for adj in G]
            lit=re.search('^'+name+r'&([0-9&]+)',tex,re.M)[1]
            form=lean.split('private def row'+name+' ')[1].split('\n\n')[0]
            assert row==[int(k)for k in lit.split('&')]==list(map(int,re.findall(r'=> (\d+)',form)))
            print(name,'degree list',list(map(len,G)),'masks',row,'dominating pairs',[(u,v) for u,v in combinations(range(9),2) if len({u,v}|G[u]|G[v])==9])
            for s,aa,bb in re.findall(r'^([2-9]) & \\\(\(([0-9,]+)\)\\\) & \\\(\(([0-9,]+)\)\\\)',tex,re.M):
                vals=aa if name=='A' else bb
                assert [F[int(s)-j,j] for j in range(5)]==[int(k)for k in vals.split(',')]
            codes=Counter({1+10*a+b:c for (a,b),c in F.items()})
            codes[0]=512-sum(codes.values())
            codes.update([3,13,13,32,32] if name=='A' else [4,23,41,0,0])
            assert sum(codes.values())==517 and max(codes.values())<1024
            masses.append(sum(x<<(10*k)for k,x in codes.items()))
    assert set(data)==set('ABCD') and masses[0]==masses[1]
    print('mass',masses[0])
    for a,b,expected in [('A','B',{(2,0):1,(0,1):1}),('C','D',{(2,0):-2,(1,1):4,(0,2):-2})]:
        F,D,I=data[a];H,E,K=data[b]
        assert lift(F,H,9)==expected and lift(H,F,9)=={idx:-c for idx,c in expected.items()}
        assert I==K and F!=H
        delta=tuple(x-y for x,y in zip(D,E))
        assert delta==((0,0,-1,-1)+(0,)*6 if a=='A' else (0,)*10)
        print(a+'-'+b,'dF',sorted(diff(F,H).items()),'dD',delta,'dI',tuple(x-y for x,y in zip(I,K)),'Q',expected)
    assert data['A'][1][1:4]==(0,0,16) and data['B'][1][1:4]==(0,1,17)

def extend(G):
    n=len(G)
    for S,_ in subsets(n):
        yield tuple(N|{n} if v in S else N for v,N in enumerate(G))+(S,)
def canonical(G):
    # Isomorphisms preserve degrees. Try every ordering within each degree class.
    groups=defaultdict(list)
    for i,N in enumerate(G):groups[len(N)].append(i)
    best=None
    for pp in product(*(permutations(groups[k]) for k in sorted(groups))):
        pi=sum(pp,());key=tuple(v in G[u] for u,v in combinations(pi,2))
        if best is None or key<best:best=key
    return best
def exhaustive():
    # Inductively test all extensions of all types up to order 6, stop after all 7-extensions.
    levels=[()]
    cumulative={}
    for n in range(8):
        Gs=[()] if n==0 else (g for G in levels for g in extend(G))
        hist={};residues={};next_level={};tested=dense=0
        for G in Gs:
            tested+=1
            I=italian(G);F,D=profile(G)
            assert I==image(F,n)
            if n<=5:assert straight(G)==I
            residue,q=divW(F)
            assert all(a+2*b<=n-4 for a,b in q)
            old=hist.setdefault(I,(residue,D,F))
            assert old[:2]==(residue,D)
            if old[2]!=F: lift(F,old[2],n)
            assert residues.setdefault(residue,I)==I
            assert cumulative.setdefault(residue,n)==n # protects comparison across orders
            ok=all(len(x)<=2 for x in complement(G))
            assert ok==(n<3 or I[6]==ternary(n)[3][6].bit_count())
            dense+=ok
            if n<7:next_level.setdefault(canonical(G),G)
        print('order',n,'extensions',tested,'I classes',len(hist),'recognized',dense,'representatives',len(next_level) if n<7 else 'not deduplicated')
        levels=next_level.values()
        if n<7: assert len(levels)==[1,1,2,4,11,34,156][n]
    # Attack the wrong conventions: a singleton self-witness, a repeated outside
    # witness, simultaneous 1s, orbits, open total domination, minimum-only counts.
    assert italian(())==(1,) and italian(graph(1,[]))==(0,1,1)
    assert italian(graph(2,[]))==(0,0,1,2,1)
    K2=graph(2,[(0,1)]);assert italian(K2)[2]==3 and profile(K2)[1][1]==2
    star=graph(4,[(0,j) for j in (1,2,3)])
    assert profile(star)[0][0,1]==1 and italian(star)[2]==1
    assert italian(graph(3,[(0,1),(1,2)]))[2]==2 # centre 2, or both ends 1
    assert italian(graph(3,[(0,1),(1,2),(0,2)]))[2]==6

def parts(N):
    # Coefficients of product of multiset factors for each possible component.
    a=[[] for _ in range(N+1)];a[0]=[()]
    for j in range(1,N+1):
        for k in ([j] if j<3 else [j,-j]):
            for t in range(j,N+1):a[t].extend(p+(k,) for p in a[t-j])
    return a
def make(p):
    edges=[];o=0
    for k in p:
        j=abs(k)
        edges.extend((o+t,o+t+1) for t in range(j-1))
        if k<0:edges.append((o+j-1,o))
        o+=j
    return graph(o,edges)
def six(L):
    sizes=Counter();todo=set(range(len(L)));dist=0
    for v,N in enumerate(L):
        second=set().union(*(L[u] for u in N))-N-{v}
        dist+=len(second)==2
    while todo:
        todo_copy={todo.pop()};vis=set()
        while todo_copy:
            v=todo_copy.pop();vis.add(v)
            todo_copy.update(L[v]-vis)
        todo-=vis
        sizes[len(vis),all(len(L[v])==2 for v in vis)]+=1
    return sizes[1,False],sizes[2,False],sum(len(row)==2 for row in L),sizes[4,True],sizes[6,True],dist
def check_formulas(p,L,F,I,sig):
    n=len(L);a,b,s,q,r,w=sig
    assert w==sum(max(0,j-4) if j>0 else -j if j<=-5 else 0 for j in p)
    if n<=1:
        assert F=={(n,0):1};return
    B=lambda j:comb(n,j)
    m=s-2*q;T=(n-3)*m+2*q
    assert F[0,1]==a and F[1,0]==0
    assert F[2,0]==comb(a,2)+b and F[1,1]==a*(n-a)+n-a-s-2*b
    assert sum(F[2-i,i] for i in range(3))==B(2)-m
    assert [sum(comb(j,i)*F[3-j,j] for j in range(4)) for i in range(4)]==[B(3),T,w,2*r]
    assert all(F[i,0]==B(i) for i in range(4,n+1)) and all(not b0 or a0+b0<4 for a0,b0 in F)
    assert (I+(0,))[2:6]==(a+F[2,0],a*(n-2)+n-s+B(3)-T+w-2*r,B(2)-m+3*B(3)-2*T+w+B(4),3*B(3)-T+4*B(4)+B(5))
    if n>=6:
        T0=3*B(3)+4*B(4)+B(5)-I[5]
        m0,twice_q=divmod(T0,n-3);s0=m0+twice_q
        w0=I[4]-B(4)+2*T0-3*B(3)+m0-B(2)
        t=I[3]-n+s0-B(3)+T0-w0
        a0=(t+n-3)//(n-2)
        assert (a0,I[2]-comb(a0+1,2),s0,twice_q,a0*(n-2)-t,w0)==(a,b,s,2*q,2*r,w)

def dense():
    cases={};low={}
    for n,level in enumerate(parts(11)):
        byI={};byS={}
        for p in level:
            L=make(p);G=complement(L);sig=six(L);I=italian(G);F,D=profile(G)
            assert image(F,n)==I
            assert I[6:]==tuple(z.bit_count() for z in ternary(n)[3][6:])
            assert byI.setdefault(I,sig)==sig and byS.setdefault(sig,I)==I
            check_formulas(p,L,F,I,sig)
            if 2<=n<=5:
                assert I[2:5] not in low.setdefault(n,{});low[n][I[2:5]]=p
                print('small-order',p,I[2:5])
            cases[tuple(sorted(p))]=(sig,I)
        print('dense',n,'types',len(level),'assignments',len(level)*3**n,'classes',len(byI))
    for j,(p,q) in enumerate([((1,1,1,4),(1,3,3)),((1,2,4),(1,3,3)),((1,1,1,1,3),(1,1,1,1,-3)),((3,-4),(-3,4)),((4,-6),(5,-5)),((1,3,-3),(1,6))]):
        (x,u),(y,v)=[cases[tuple(sorted(t))] for t in [p,q]]
        assert u!=v and [k for k in range(6) if x[k]!=y[k]]==[j]
        print('omit',j+1,p,x,q,y)
    for n in range(9,12): assert cases[(n,)]==cases[(-5,n-5)]
    assert six(make((-4,1)))[3]==1 # division remainder exception at five
    print('direct dense ternary word count',sum(len(c)*3**n for n,c in enumerate(parts(11))))
if __name__=='__main__':
    examples();exhaustive();dense();print('PASS')
