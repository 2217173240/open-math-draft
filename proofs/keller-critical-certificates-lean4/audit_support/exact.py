"""Independent (stdlib-only) checks. No imports of the proposed solution, its checker,
or wave9d. Run python3 -B audit_support/exact.py. Integers label vertices, unordered
pairs label edges. Read the two graph tables and Lean literals as untrusted *data*.
"""
import re,random,itertools as it,collections as co
from pathlib import Path
base=Path(__file__).resolve().parent.parent
def pair(a,b):
    assert a!=b
    return (min(a,b),max(a,b))
def neigh(n,E):
    A=[set() for _ in range(n)]
    for u,v in E:
        assert 0<=u<v<n
        A[u].add(v);A[v].add(u)
    return A
def tf(n,E):
    A=neigh(n,E)
    return all(A[i].isdisjoint(A[j]) for i,j in E)
def proper(E,c):
    return all(c[i]!=c[j] for i,j in E)
def distances(A,x,comp=False):
    D={x:0};q=co.deque([x])
    while q:
        u=q.popleft()
        for v in (set(range(len(A)))-A[u]-{u} if comp else A[u]):
            if v not in D:D[v]=D[u]+1;q.append(v)
    return D
def colorings(n,E,k=3):
    # Dynamic minimum remaining domain, degree and index tie breakers.
    # Restricted growth removes only permutations of the color names.
    A=neigh(n,E);C=[-1]*n;free=set(range(n));masks=[(1<<k)-1]*n
    def dfs(count):
        if not free:
            yield tuple(C);return
        v=min(free,key=lambda i:(bin(masks[i]).count('1'),-len(A[i]),i))
        free.remove(v)
        for c in range(min(k,count+1)):
            bit=1<<c
            if not bit&masks[v]:continue
            C[v]=c
            changed=[w for w in A[v]&free if masks[w]&bit]
            for w in changed:masks[w]^=bit
            if all(masks[w] for w in changed):yield from dfs(max(c+1,count))
            for w in changed:masks[w]|=bit
        C[v]=-1;free.add(v)
    yield from dfs(0)
def paint(n,E,k=3):
    a=next(colorings(n,E,k),None)
    if a is not None: assert proper(E,a) and all(0<=c<k for c in a)
    return a
def critical(n,E):
    assert tf(n,E) and paint(n,E) is None and paint(n,E,4)
    for e in E:
        d=paint(n,E-{e})
        assert d and d[e[0]]==d[e[1]],e
    return len(E)
def verify_host(n,G,x,z,sub):
    # Check all missing edges independently of the order used to saturate.
    A=neigh(n,G)
    assert tf(n,G) and paint(n,G) and len(A[x])==3
    assert len(distances(A,0,True))==n and distances(A,x)[z]==3
    assert pair(x,z) not in G and pair(x,z) in sub and sub<=G|{pair(x,z)}
    unblocked=[]
    for u,v in it.combinations(range(n),2):
        if (u,v) not in G and not A[u]&A[v]:
            unblocked.append((u,v))
            assert not paint(n,G|{(u,v)})
    reps={frozenset(S):i for i,S in enumerate(A)}
    R=set(reps.values())
    assert len({frozenset(A[i]&R) for i in R})==len(R)
    return len(R),len(unblocked)
def saturate(n,S,key):
    assert paint(n,S) and tf(n,S)
    G=S.copy(); A=neigh(n,G);todo=sorted(set(it.combinations(range(n),2))-S)
    random.Random(key).shuffle(todo)
    for u,v in todo:
        if A[u]&A[v]:continue
        if paint(n,G|{(u,v)}):
            G.add((u,v)); A[u].add(v);A[v].add(u)
    return G
def rooted(m):
    # Make the fixed graph by listing all external edges at each STAR vertex.
    E={pair(0,i) for i in (1,2,3,4)}
    for v,adj in enumerate([[6,8,9,12,15,17,19],[7,10,12,13,16,18,19],
                            [5,8,11,14,16,17,20],[5,9,13,18,20]],1):
        E.update(pair(v,i) for i in adj)
    E.update((i,i+1) for i in (5,6,7,9,10,11,13,14,15,17,19))
    for i in range(3*m):
        E.add(pair(21+i,21+(i+1)%(3*m)));E.add((1+i%3,21+i))
    return 21+3*m,E
def check_literals():
    n,E=rooted(0)
    lean=(base/'Solution_Full.lean').read_text()
    def data(k):
        seg=lean.split('private def '+k+' :')[1].split('| _ =>')[0]
        return {int(i):int(v) for i,v in re.findall(r'\|\s*(\d+)\s*=>\s*(\d+)',seg)}
    masks=data('mask'); rows=data('rowData')
    assert {i:sum(2**v for v in s) for i,s in enumerate(neigh(n,E))}==masks
    assert {divmod(k,21) for k in rows}==E
    for k,v in rows.items():
        c=[v//3**i%3 for i in range(24)]
        assert len(set(c[21:]))==3 and {e for e in E if c[e[0]]==c[e[1]]}=={divmod(k,21)}
        assert all(c[r+1]!=c[r+21] for r in range(3))
    mono=int(re.search(r'monoData : ℕ := (\d+)',lean)[1])
    col=[mono//3**i%3 for i in range(21)]
    assert col[1:5]==[0]*4 and proper(E,col)
    print('Read-only literal check: 21 masks, 41 distinct deleted edges, 41 periods, monoData OK')
def matmul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)
def transfer():
    # For each of 3^4 leaf words, fix x=0. A path contributes a product of 3x3
    # transition matrices or scalar zero. For the repeated three ring steps use
    # Boolean supports of powers. A closed allowed walk is a diagonal entry.
    n,E=rooted(0);A=neigh(n,E); colors=range(3)
    def supports(M):return tuple(tuple(int(x>0) for x in r) for r in M)
    orbits=co.Counter()
    for deletion in [None]+sorted(E):
        hit=False
        for row in it.product(colors,repeat=4):
            c=(0,)+row
            if any(c[i]==c[j] for i,j in E-{deletion} if j<5):continue
            ways=1
            for start,stop in [(5,9),(9,13),(13,17),(17,19),(19,21)]:
                ct=None
                for i in range(start,stop):
                    forb={c[v] for v in A[i] if v<5 and pair(v,i)!=deletion}
                    ct=[(j not in forb)*(1 if ct is None else sum(ct[k] for k in colors if (i-1,i)==deletion or k!=j)) for j in colors]
                ways*=sum(ct)
            if not ways:continue
            if deletion is None: assert row[0]==row[1]==row[2]
            M=tuple(tuple(int(i==j) for j in colors) for i in colors)
            for a in row[:3]:
                M=matmul(M,tuple(tuple(int(i!=j and j!=a) for j in colors) for i in colors))
            seq=[]; seen={};R=supports(M)
            while (R,(len(seq)+1)%2) not in seen:
                seen[(R,(len(seq)+1)%2)]=len(seq)
                seq.append(any(R[i][i] for i in colors))
                R=supports(matmul(R,M))
            stem=seen[(R,(len(seq)+1)%2)];period=len(seq)-stem
            assert period%2==0
            orbits[(stem,period)]+=1
            if deletion is None:assert not any(seq[::2]) and all(seq[1::2])
            elif all(seq[::2]):hit=True
        if deletion:assert hit,deletion
    assert orbits
    print('Boolean ring transfer, parity included, (preperiod,period) frequencies',sorted(orbits.items()))
def family():
    check_literals();transfer()
    for m in [1,2,3,4,5,6,7,9]:
        n,K=rooted(m);A=neigh(n,K);S=K-{(0,4)};B=neigh(n,S)
        if m==1:assert not tf(n,K);print('m=1 excluded, ring triangle');continue
        if not m%2:assert paint(n,K);print('m=',m,'excluded, 3-colorable');continue
        assert A[0]=={1,2,3,4} and len(K)==41+6*m
        assert all(len(A[i])==3 and B[i]&B[0] for i in range(5,n))
        assert all(B[i]&B[4] for i in B[0])
        drops=critical(n,K)
        T=S|{(21+3*j,23+3*i) if j<=i else (23+3*i,21+3*j) for i in range(m) for j in range(m) if i!=j}
        # Explicit H_m restriction: no possible extra old pair, even before coloring.
        U={0,1,2,3}|set(range(21,n));H=neigh(n,{e for e in T if set(e)<=U})
        for j in range(m):
            a,b,c=21+3*j,22+3*j,23+3*j
            assert H[a]=={1,b}|{23+3*i for i in range(m) if i!=j}
            assert H[b]=={2,a,c} and H[c]=={3,b}|{21+3*i for i in range(m) if i!=j}
        assert all((u,v) in T or H[u]&H[v] for u,v in it.combinations(sorted(U),2))
        assert len({frozenset(H[u]) for u in U})==len(U)
        cores=[]
        for idx,start in enumerate([T,T,S]):
            G=saturate(n,start,17*idx+m)
            assert S<=G
            h=verify_host(n,G,0,4,K);cores.append(h[0])
            if start==T:assert h[0]>=m and {e for e in G-T if set(e)<=U}==set()
        print('m',m,'order',n,'DSATUR deletes',drops,'core sizes two protected and one unrestricted',cores,flush=True)
def myc(k):
    E=set()
    for i in range(k):
        E.add(pair(i,(i+1)%k))
        E.add(pair(i+k,2*k))
        for j in [-1,1]:E.add(pair(i+k,(i+j)%k))
    return 2*k+1,E
def g12():
    # Read all 12 rows in Keller Table 2, including both directions. Relabel in
    # order u0..4,w0..4,center,t. Also construct directly from the Mycielskian.
    tex=(base/'audit_support/table2.txt').read_text()
    names=['u_'+str(i) for i in range(5)]+['w_'+str(i) for i in range(5)]+['c','t']
    body=tex
    N={}
    for line in body.strip().splitlines():
        a,b,c,d=re.findall(r'\$([^$]+)\$',line)
        for p,q in ((a,b),(c,d)):N[names.index(p)]={names.index(t) for t in q.split(',')}
    _,M=myc(5);G=M-{(0,6)}|{(1,11),(4,11),(6,11)}
    assert [N[i] for i in range(12)]==neigh(12,G)
    assert verify_host(12,G,0,6,M)==(12,2)
    print('G12 exact source rows, twins, two unsaturated-by-triangles pairs, 3-color partitions',len(list(colorings(12,G))))
    # Chris's MO answer 368994: central pentagon starts at top then left.
    # Outer w0 has no edge to center. Added top is adjacent to w0,w1,w2,w4.
    MO=(M-{(5,10)})|{(5,11),(6,11),(7,11),(9,11)}
    print('MO example, core and unblocked-by-triangle count',verify_host(12,MO,5,10,M),'partitions',len(list(colorings(12,MO))))
    assert max(map(len,neigh(12,MO)))!=max(map(len,N.values()))
    return G
def trials(n,K,x,z):
    if x==z or pair(x,z) not in K:return
    E=K-{pair(x,z)};L=neigh(n,E)[x]
    if len(L) not in (2,3):return
    for third in ([None] if len(L)==3 else sorted(set(range(n+1))-L-{x,z})):
        h=n+(third==n);Y=E if third is None else E|{pair(x,third)}
        A=neigh(h,Y);B=A[x]
        if not tf(h,Y) or z in B or A[z]&B:continue
        for c in colorings(h,Y):
            if c[x]!=c[z] or len({c[b] for b in B})!=2:continue
            eligible={w:{b for b in B if not A[b]&A[w] and c[b]!=c[w]}
                      for w in set(range(h))-B-{x} if c[w]!=c[x]}
            if not all(eligible.values()):continue
            R=Y|{pair(w,b) for w,Ls in eligible.items() if not A[w]&B for b in Ls}
            assert proper(R,c) and tf(h,R)
            A2=neigh(h,R);F={i for i in set(range(h))-B-{x} if not A2[i]&B}
            assert z in F and all(c[i]==c[x] for i in F)
            a,b,q=next((a,b,q) for a,b,q in it.permutations(sorted(B)) if c[a]==c[b]!=c[q])
            yield h,R,F,(a,b,q),third,all(bs-A[w] for w,bs in eligible.items()),len(R-Y)
def attach(n,K,x,z,tr,G12,seed):
    # Glue by taking unions of copies *of the PRIMARY SOURCE*, with all labels
    # shared except w1. This does not use the private seven-vertex wiring table.
    h,R,F,(a,b,q),third,fresh,added=tr
    S=R.copy()
    for w in F:
        f=[x,a,h,h+1,b,h+2,w,h+3,h+4,q,h+5,h+6]
        assert len(set(f))==12
        S.update(pair(f[i],f[j]) for i,j in G12)
    assert h<=n+1 and h+7<=n+8
    assert tf(h+7,S) and paint(h+7,S)
    assert all(not paint(h+7,S|{pair(x,w)}) for w in F)
    G=saturate(h+7,S,seed)
    r=verify_host(h+7,G,x,z,K)
    return h+7,len(F),len(G-K),r
def occurrence():
    G12=g12()
    for k in (5,7,9):
        n,K=myc(k);critical(n,K);A=neigh(n,K)
        patterns=co.Counter();tested=set()
        for x,z in it.product(range(n),repeat=2):
            arr=list(trials(n,K,x,z))
            if x==z or pair(x,z) not in K:
                assert not arr;continue
            cases=tuple(sorted(set('plain' if t[4] is None else 'fresh' if t[4]==n else 'old' for t in arr)))
            patterns[(len(A[x]),cases,any(t[5] for t in arr))]+=1
            for t in arr:
                key=(len(A[x]),len(A[z]),'fresh' if t[4]==n else 'orig',min(2,len(t[2])),bool(t[6]))
                if key not in tested:
                    tested.add(key)
                    print('M(C%d)'%k,'edge',x,z,'Y',t[0],'insertions',t[6],'host order, |F|, extra edges, (core, far pairs)',attach(n,K,x,z,t,G12,12*k+x))
        print('M(C%d)'%k,'all oriented edges (degree, successful choices, success under new-only contacts)',sorted(patterns.items()),flush=True)
        if k==5:
            assert any(key[0]==3 and key[1]==('fresh',) for key in patterns)
            assert any(key[1] and not key[2] for key in patterns)
            assert any(key[0]==5 and key[1]==() for key in patterns)
            # Under the literal definition two isolates are permitted. An old
            # isolate can supply the extra leaf; further isolates can be far.
            critical(n+2,K)
            for x,z in ((5,10),(0,6)):
                tt=list(trials(n+2,K,x,z));assert tt
                for t in (max(tt,key=lambda v:len(v[2])),next((t for t in tt if t[4]==n),tt[0])):
                    print('plus isolates',x,z,'third',t[4],attach(n+2,K,x,z,t,G12,0))
def hovey(cols):
    # Outer row vertices j use index j-1, middle row j uses cols+j-2.
    n=2*cols-2;M={j:cols+j-2 for j in range(2,cols)}
    E={pair(i,j) for i,j in it.combinations(range(cols),2) if (i-j)%2 and j-i>1}
    E.update(pair(M[j],i) for j in M for i in (j-2,j-1,j))
    x,z=M[2],M[cols-1];e=pair(x,z);K=E|{e}
    A=neigh(n,E);assert tf(n,K) and not paint(n,K)
    assert len([i for i,v in distances(A,x).items() if v==3])==cols-5
    assert len(list(colorings(n,E)))==1
    assert verify_host(n,E,x,z,K)[0]==n
    if cols>=12:assert (0,11) in E and not paint(n,K-{(0,11)})
    # Edge-minimal extraction is not licensed to transfer forced colors.
    L=K.copy()
    for f in sorted(E,reverse=True):
        if not paint(n,L-{f}):L.remove(f)
    critical(n,L)
    B=neigh(n,L);far=[i for i in range(n) if i!=x and i not in B[x] and not (B[x]-{z})&B[i]]
    failed=[i for i in far if paint(n,L-{e}|{pair(x,i)})]
    print('Hovey',cols,'columns, |F|',cols-5,'whole edges / extracted',len(K),len(L),'degree at x',len(B[x]),'failed H vertices',failed)
if __name__=='__main__':
    family();occurrence()
    for num in [10,12,14]:hovey(num)
    print('OK')
