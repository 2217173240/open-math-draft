"""Independent referee tests over Q, Python 3 standard library. No solver imports.

Matrices are row lists acting on columns, indexed from zero. A graph of basis
arrows (j,i) means e_j -> e_i. No random or floating-point ranks. In the
negative tests the block system finds an actual forced chain for each probe.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from random import Random
rng=Random(810061)

def zero(n,m=None):return [[0]*(n if m is None else m) for i in range(n)]
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def tr(A):return [list(c) for c in zip(*A)]
def mul(A,B):
    assert len(A[0])==len(B)
    C=zero(len(A),len(B[0]))
    for i,row in enumerate(A):
        for j,x in enumerate(row):
            if x:
                for k,y in enumerate(B[j]):
                    if y:C[i][k]+=x*y
    return C
def powm(A,r):
    R=eye(len(A))
    for _ in range(r):R=mul(R,A)
    return R
def add(A,B,a=1):
    return [[x+a*y for x,y in zip(u,v)] for u,v in zip(A,B)]
def arr(n,arrows):
    A=zero(n)
    for x,y in arrows:A[y][x]+=1
    return A
def cols(A,S):return [[r[i] for i in S] for r in A]
def gauss(A):
    a=[[Q(x) for x in row] for row in A]
    piv=[]
    for j in range(len(a[0])):
        i=len(piv)
        k=next((k for k in range(i,len(a)) if a[k][j]),None)
        if k is None:continue
        a[i],a[k]=a[k],a[i]
        z=a[i][j]
        a[i]=[x/z for x in a[i]]
        for h in range(len(a)):
            if h!=i and a[h][j]:
                y=a[h][j]
                a[h]=[x-y*z for x,z in zip(a[h],a[i])]
        piv.append(j)
    return a,piv
def rank(A):return len(gauss(A)[1])
def ker(A):
    a,piv=gauss(A)
    n=len(A[0])
    out=[]
    for j in range(n):
        if j in piv:continue
        v=eye(n)[j]
        for i,t in enumerate(piv):v[t]=-a[i][j]
        out.append(v)
    return out  # basis as list of vectors
def inverse(A):
    n=len(A)
    a,p=gauss([r+s for r,s in zip(A,eye(n))])
    assert p==list(range(n))
    return [r[n:] for r in a]
def basis(V):
    return [V[i] for i in gauss(tr(V))[1]] if V else []
def conj(A,S):return mul(mul(S,A),inverse(S))
def mix(n):
    S=eye(n)
    for _ in range(2*n):
        i,j=rng.sample(range(n),2)
        S[i]=[x+2*y for x,y in zip(S[i],S[j])]
    return S

# Inventory all possible nilpotent output types by following the arrows of
# each candidate input block in steps of k. The invertible part is arbitrary.
def partitions(m,h):
    if m==0:yield ()
    for j in range(min(h,m),0,-1):
        for p in partitions(m-j,j):yield (j,)+p
@lru_cache(None)
def possible(m,k):
    table={}
    for inp in partitions(m,m):
        out=[]
        for s in inp:
            for start in range(min(k,s)):
                out.append(len(range(start,s,k)))
        table.setdefault(tuple(sorted(out,reverse=True)),inp)
    return table
def jordan():
    total=good=forced=unattainable=0
    for n in range(7,19):
        for k in range(2,n-1):
            for m in range(n+1):
                tab=possible(m,k)
                for p in partitions(m,m):
                    total+=1
                    r=n-len(p)
                    if p in [(),(1,)*m] or (max(p,default=0)<=2 and p.count(2)<=k and len(p)>=k):
                        assert p in tab
                        good+=1
                    if p in tab and max(p,default=0)>=2:
                        assert r<=n-k
                        forced+=1
                    if r<=n-k and p not in tab:unattainable+=1
    assert (4,1,1,1) not in possible(7,3) and unattainable>0
    print('Zero primary types n=7..18:',total,'sufficient tests',good,
          'nonregular powers',forced,'low-rank nonpowers',unattainable)

# Reconstruct roots on A^3=A^2 by matching the inventory above to actual
# rational chains, not by assuming a particular length or shift placement.
def root(A,k):
    n=len(A)
    P=mul(A,A)
    assert mul(A,P)==P
    if P==A:return A
    nil=ker(P)
    heads=[]; tails=[]
    for v in nil:
        u=mul(A,tr([v]))
        w=tr(u)[0]
        if len(basis(tails+[w]))>len(tails):
            heads.append(v);tails.append(w)
    singles=basis(tails+ker(A))[len(tails):]
    chains={2:list(zip(heads,tails)),1:[(v,) for v in singles]}
    part=(2,)*len(heads)+(1,)*len(singles)
    inp=possible(len(nil),k)[part]
    vectors=[];edges=[]
    for size in inp:
        start=len(vectors)
        block=[None]*size
        for i in range(min(k,size)):
            js=range(i,size,k)
            chain=chains[len(js)].pop()
            for q,v in zip(js,chain):block[q]=v
        vectors+=block
        edges.extend((start+j,start+j+1) for j in range(size-1))
    vectors+=basis(tr(P))
    edges.extend((i,i) for i in range(len(nil),n))
    assert len(vectors)==n and rank(vectors)==n
    R=conj(arr(n,edges),tr(vectors))
    assert powm(R,k)==A
    return R

def nonzero_jordan():
    # Triangular recursion by superdiagonals, including repeated eigenvalues.
    for n,k in [(7,2),(7,5),(8,6),(9,7),(11,8),(12,9)]:
        A=zero(n); R=zero(n)
        for i in range(n):
            R[i][i]=2 if i<n-2 else 1
            A[i][i]=R[i][i]**k
            if i+1<n:A[i][i+1]=1
        for j in range(1,n):
            for i in range(n-j):
                a,b=R[i][i],R[i+j][i+j]
                c=sum(a**s*b**(k-1-s) for s in range(k))
                R[i][i+j]=Q(A[i][i+j]-powm(R,k)[i][i+j],c)
        S=mix(n)
        assert powm(conj(R,S),k)==conj(A,S)
    print('Triangular roots after nonorthogonal conjugation: 6/6')

def witness(label,k,b,C,M,N):
    n=len(C)
    X,Y=root(M,k),root(N,k)
    assert add(powm(X,k),mul(powm(Y,k),b))==C
    assert rank(b)==n-2
    # Check both the sparse data and a nonsymmetric change of basis. Return to
    # the actual left coefficient, without transposing the order away again.
    wrong=0
    for S in (eye(n),mix(n)):
        B,T,U,V=[tr(conj(H,S)) for H in (b,C,X,Y)]
        assert rank(B)==n-2
        assert add(powm(U,k),mul(B,powm(V,k)))==T
        wrong+=int(add(powm(U,k),mul(powm(V,k),B))!=T)
    print('witness',label,'n,k',n,k,'rank target/M/N',rank(C),rank(M),rank(N),
          'reversed-order mismatches',wrong)
    return wrong

def projected(n,k,g,U,E,q,label,expected):
    # W is a coordinate space, E is a list of possibly oblique basis vectors.
    b=arr(n,[(i,i-2) for i in range(2,n)])
    A=arr(n,[(1,0)])
    C=add(A,mul(g,b))
    W=basis(tr(C)); G=tr(mul(g,tr(W)))
    S=basis(U+G)
    assert len(basis(U+E))==len(W)==len(U)+len(E)
    assert len(basis(U+E+W))==len(W)
    assert mul(q,q)==q and mul(q,tr(U))==zero(n,len(U)) and mul(q,tr(E))==tr(E)
    assert len(basis(tr(mul(g,tr(S)))))==len(basis(G))
    # Intersect by annihilating U through all its orthogonal equations.
    ann=ker(U)
    GS=mul(g,tr(S))
    B=ker(mul(ann,GS))
    true_bad=tr(mul(tr(S),tr(B)))
    weak_bad=[tr(mul(tr(S),tr([v])))[0] for v in ker(GS)]
    overlap=len(U)+len(basis(G))-len(S)
    assert len(true_bad)==len(U)==len(weak_bad)+overlap
    assert len(basis(true_bad+E))==len(W)
    CU=mul(C,tr(U))
    uk=[tr(mul(tr(U),tr([v])))[0] for v in ker(CU)]
    assert len(basis(tr(CU)+uk))==len(U)
    assert len(basis(tr(CU)+uk+E))==len(W)
    # t computed by exact linear equations on a basis for W.
    t=len(ker(mul(g+eye(n)[-2:],tr(W))))
    assert t>n-k and (t,overlap)==expected
    M=add(C,mul(q,C),-1);N=mul(q,g)
    assert rank(powm(M,2))==rank(powm(M,3))
    assert rank(powm(N,2))==rank(powm(N,3))
    print('  t,dim(W),dim(gW),overlap,weak/full bad dimensions:',t,len(W),len(basis(G)),overlap,len(weak_bad),len(true_bad))
    assert witness(label,k,b,C,M,N)==2

def positives():
    n=7;b=arr(n,[(i,i-2) for i in range(2,n)])
    witness('zero',2,b,zero(n),zero(n),zero(n))
    witness('rank-one',5,b,arr(n,[(1,0)]),arr(n,[(1,0)]),zero(n))
    witness('full',5,b,eye(n),eye(n),zero(n))
    for d in (2,3,4,5):
        n=3*d+2;k=n-d
        # t=d, target rank 2d+1. Let the two terms cancel on d-1 rows.
        J=arr(n,[(1,0)])
        I=list(range(2,d+1))
        D=[i for i in range(n-2) if i not in I]
        b=arr(n,list(zip(range(d+1,n),D)))
        for i in I:b[i][i]=-1
        P=arr(n,[(i,i) for i in I])
        N=arr(n,[(i,i) for i in range(1,2*d+1)]+list(zip(range(2*d+1,3*d),I)))
        M=add(J,P);g=add(N,P,-1);C=add(J,mul(g,b))
        assert rank(C)==2*d+1 and rank(mul(g,C))==d+1
        assert C[-1]==C[-2]==[0]*n and mul(N,N)==N
        assert witness('equality t=d',k,b,C,M,N)==2
    n=8;k=6;V=eye(n)
    projected(n,k,arr(n,[(4,2),(5,3)]),[V[0],V[2]],[V[3]],arr(n,[(3,3)]),'C(Z)=0 odd W',(3,0))
    q=arr(n,[(2,2)]);q[3][2]=-1
    projected(n,k,arr(n,[(1,2),(4,3)]),[V[0],V[3]],[tr(q)[2]],q,'high rank odd W',(3,0))
    projected(n,k,arr(n,[(3,3),(4,1),(5,2)]),[V[0],V[3]],[V[1],V[2]],arr(n,[(1,1),(2,2)]),'cut, gW inside U',(3,1))
    n=11;k=8;V=eye(n)
    g=arr(n,[(3,4),(4,3),(5,4),(6,1),(7,2),(8,5)])
    U=[V[i] for i in (0,2,3)]
    E=[V[i] for i in (1,4,5)]
    q=arr(n,[(i,i) for i in (1,4,5)])
    # A deliberately bad complement passes avoidance with ker(g). It sends
    # e8 -> e5 -> e4 -> 0, even though ge4=e3 != 0.
    bad=mul(q,g)
    assert tr(powm(bad,2))[8]==V[4] and tr(powm(bad,3))[8]==[0]*n
    assert tr(g)[4]==V[3] and rank(cols(g,[0,2,3,4]))==2
    assert rank(E+[V[0],V[2]])==5  # E avoids the weak bad space
    assert rank(E+U)==6 and rank(E+[V[0],V[2],V[4]])<6
    assert all(max(p,default=0)<3 for m in range(n+1) for p in possible(m,k))
    print('Rejected kernel-only complement: ranks N,N^2,N^3',*[rank(powm(bad,j)) for j in (1,2,3)])
    q[3][4]=1
    E[1]=tr(q)[4]
    projected(n,k,g,U,E,q,'oblique correction',(4,1))

def coordinate_splits():
    # Search *all* coordinate output splittings for sparse maps in the hard
    # stratum at the two smallest sizes. No capacity criterion selects U or E.
    # Check admissibility from the independent partition inventory instead.
    counts=Counter()
    def zpart(p,n):
        a=set(range(n));ranks=[n]
        for _ in range(n+1):
            a={p[i] for i in a if i in p}
            ranks.append(len(a))
        at_least=[a-b for a,b in zip(ranks,ranks[1:])]
        return tuple(j for j in range(n,0,-1) for _ in range(at_least[j-1]-at_least[j]))
    for n,k in [(7,5),(8,6)]:
        for shift in (0,1,2):
            b={i:i-shift for i in range(2,n)}
            D=set(b.values())
            for w in (3,4):
                for extra in combinations(range(1,n),w-1):
                    W={0,*extra}
                    for src in permutations(sorted(D),w-1):
                        if len((W&D)-set(src))<=n-k:continue
                        g=dict(zip(src,extra))
                        C={i:g[j] for i,j in b.items() if j in g}
                        C[1]=0
                        assert set(C.values())==W
                        count=0
                        for rest in combinations(extra,(w+1)//2-1):
                            U={0,*rest}
                            M={i:j for i,j in C.items() if j in U}
                            N={i:j for i,j in g.items() if j not in U}
                            assert C=={**M,**{i:N[j] for i,j in b.items() if j in N}}
                            shapes=[zpart(p,n) for p in [M,N]]
                            valid=all(p in possible(sum(p),k) for p in shapes)
                            counts['pairs']+=1
                            count+=int(valid)
                        counts['valid']+=count
                        counts[(n,shift)]+=1
                        if count==0:counts['needs_oblique']+=1
    print('Sparse hard targets by (n,dim ker(b) intersect im(b)), splits and valid:',dict(counts))
    assert counts['pairs']>0 and counts['valid']>0

def negatives():
    # Block certificate with paired preimages R and endpoints T of dimension m.
    # For arbitrary discrepancy P of rank <= d, seek x != 0 and y satisfying
    # PT x=0, PR x + PT y=0. The rank of this stacked matrix is at most
    # rank(PT)+rank(P), leaving >=m-rank(P) independent x projections.
    # Then N(Rx+Ty)=Tx and N(Tx)=0 for ANY extension N of (f-P)|D.
    probes=targets=0
    for n,k in [(9,7),(10,8),(11,9),(12,9),(14,11),(15,11),(16,14)]:
        d=n-k;m=d+1
        assert 3*k>2*n+2
        for shift in (0,1,2):
            b=arr(n,[(i,i-shift) for i in range(2,n)])
            D=list(range(2-shift,n-shift))
            assert rank(b)==n-2 and rank(mul(b,b))==n-2-shift
            # Place J in R if J lies in D, hence NEVER in im(f).
            R,T,H=D[:m],D[m:2*m],D[2*m:2*m+d-1]
            f=arr(n,list(zip(R,T))+[(i,i) for i in H])
            C=add(arr(n,[(1,0)]),mul(f,b))
            assert rank(C)==2*d+1 and tr(C)[1]==eye(n)[0] and not any(tr(C)[0])
            S=mix(n); B=tr(conj(b,S)); target=tr(conj(C,S))
            assert rank(B)==n-2 and rank(target)==2*d+1
            # Enumerated zero-primary types imply M has rank <=d. Hence any
            # N would have rank >=d+1, ruling out ALL its nonregular types.
            assert max(n-len(p) for j in range(n+1) for p in possible(j,k) if max(p,default=0)>1)==d
            targets+=1
            for r in range(d+1):
                for h in range(r+1):
                    for _ in range(3):
                        V=zero(n)
                        for i in range(r):
                            V[i][T[i] if i<h else R[i]]=1
                            for j in D[2*m:]:V[i][j]=rng.randint(-2,2)
                        P=mul(mix(n),V)
                        PT,PR=cols(P,T),cols(P,R)
                        assert rank(P)==r and rank(PT)==h
                        K=ker([a+[0]*m for a in PT]+[a+b for a,b in zip(PR,PT)])
                        assert len(basis([v[:m] for v in K]))>=m-r>0
                        v=next(v for v in K if any(v[:m]))
                        a=mul(cols(eye(n),R+T),tr([v]))
                        w=mul(cols(eye(n),T),tr([v[:m]]))
                        N=add(f,P,-1)
                        # Vary action arbitrarily off D.
                        for j in set(range(n))-set(D):
                            for i in range(n):N[i][j]=rng.randint(-2,2)
                        assert mul(N,a)==w and any(tr(w)[0]) and mul(N,w)==zero(n,1)
                        probes+=1
    print('Obstructions: actual coefficient/target pairs',targets,'exact chain probes',probes)
if __name__=='__main__':
    jordan()
    nonzero_jordan()
    positives()
    coordinate_splits()
    negatives()
    print('PASS')
