"""Small exact cross-check, independent of polynomial recursion in the definitions."""
from itertools import combinations_with_replacement
from collections import Counter,defaultdict
from fractions import Fraction
from math import prod
def bits(m):return [i for i in range(m.bit_length()) if m>>i&1]
def sub(m):return range(1<<m)
def one(s):return len(s)==1
def make(t):
    if t=='o':return [1]
    op,l,r=t;L=make(l);R=make(r);a=len(L);b=len(R)
    return [x+(((1<<b)-1)<<a if op=='s' else 0) for x in L]+[x<<a for x in R]
def solve(t):
    U=make(t);n=len(U);D=[sum(1<<j for j in range(n) if U[j]>>i&1) for i in range(n)]
    def union(g,A):
        r=0
        for i in A:r|=g[i]
        return r
    direct=Counter();w0=Counter();row=Counter()
    for m in sub(n):
        A=bits(m);lo=[i for i in A if D[i]&m==1<<i];hi=[i for i in A if U[i]&m==1<<i]
        if all((D[j]&U[i])&~m==0 for i in A for j in A) and len(A)==len(lo):
            w0[(len(bits(union(D,hi))),len(bits(union(U,lo))))]+=1
        if all(i==j or U[i]>>j&1==0 for i in A for j in A):
            direct[(len(bits(union(D,A))),len(bits(union(U,A))))]+=1
        if union(D,A)==m:
            N=[i for i in range(n) if not (m>>i&1) and D[i]&~m==1<<i]
            row[(len(bits(union(D,N))),n-len(A))]+=1
    assert direct==w0==row
    for k in range(1,n):
        cut=not any(0<i<=k and j<=n-k for i,j in direct)
        have=any(len(bits(m))==k and all(not (m>>i&1) or U[i]|m==(1<<n)-1 for i in range(n)) for m in sub(n))
        assert cut==have
    return direct
def form(t):
    if t=='o':return Counter({(0,0):1,(1,1):1})
    op,l,r=t;A=form(l);B=form(r);F=Counter();a=len(make(l));b=len(make(r))
    if op=='p':
        for (i,j),c in A.items():
            for (k,h),e in B.items():F[i+k,j+h]+=c*e
    else:
        F[0,0]=1
        for (i,j),c in A.items():
            if i:F[i,j+b]+=c
        for (i,j),c in B.items():
            if i:F[i+a,j]+=c
    return F
o='o'
def s(l,r):return ('s',l,r)
def p(l,r):return ('p',l,r)
def A(n):return p(o,A(n-1)) if n>1 else o
def C(n):return s(o,C(n-1)) if n>1 else o
E={o,s(p(C(2),A(2)),o)}
for a in range(1,6):
    for b in range(1,6):
        if a+b<=9:
            for f in (A,C):
                for g in (A,C):E.add(s(f(a),g(b)))
for l,r in [(p(o,C(2)),p(o,C(3))),(p(C(2),C(2)),p(C(2),A(2))),(s(o,p(o,C(2))),p(A(3),o))]:
    E.update([s(l,r),s(r,l),p(l,r)])
terms=[];cuts=0
for t in sorted(E,key=str):
    F=solve(t);assert form(t)==F;cuts+=len(make(t))-1
    if t==o or t[0]=='s':terms.append((t,F))
print('selected orders:',len(E),'cut checks:',cuts,'connected expressions:',len(terms))
def M(F):return max(max(i,j) for i,j in F if min(i,j)==1)
def slices(F,U):
    H={}
    for (i,j),c in F.items():
        if i+j==0:continue
        k=U*i-j
        assert k>=0 and k not in H
        H[k]=(i,c)
    return H
pairs=0;ties=0;example=None
for (p1,F),(q1,G) in combinations_with_replacement(terms,2):
    U=max(M(F),M(G));P=slices(F,U);Q=slices(G,U)
    for k in set(P)|set(Q):
        i,a=P.get(k,(0,0));j,b=Q.get(k,(0,0))
        if a*b and i!=j:
            assert abs(i-j)==1
            ties+=1
            if a==b and example is None:example=(p1,q1,U,k,(i,a),(j,b))
        for c in (1,2,3,5):
            r=Fraction(-1,c)
            assert (a*r**i==b*r**j)==((i,a)==(j,b))
    pairs+=1
print('pairs:',pairs,'adjacent-row ties:',ties,'positive evaluation W=1 loses distinction:',example)
assert example is not None
# Fails with a unilateral bound from x-degree one only.
for t,F in terms:
    U=max(j for i,j in F if i==1)
    try:slices(F,U)
    except AssertionError:
        print('one-sided bound fails:',t,'U=',U,'F=',sorted(F.items()));break
else:raise AssertionError("missing unilateral countercheck")
W=s(p(C(2),A(2)),o)
F=solve(W)
assert max(j for i,j in F if i==1)==3 and M(F)==5
assert F[2,2]==F[3,5]==1 and 2*3-2==3*3-5
print('witness rows (2,2), (3,5) both grade 4 at U=3, separated at U=5')
# Omitting the w-condition gives a crossing term even on a chain of length two.
assert solve(C(2))[2,2]==0
print('chain of two: full convex-set projection includes (2,2), surviving projection does not')
