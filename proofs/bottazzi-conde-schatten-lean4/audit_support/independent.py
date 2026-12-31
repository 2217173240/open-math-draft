"""Independent tests. Standard library only. Run python3 -B independent.py, without -O.
Matrix entries are rational, via the exact real representation of complex matrices.
Use polynomial spectral projectors on both Grams, trace moments to derive the
cubic of the mean, then directed rational enclosures on its ACTUAL spectrum.
No use of the solver's bases, scalar Jensen estimates, order bounds or scripts."""
from fractions import Fraction as Q
from math import isqrt
from decimal import Decimal, localcontext
assert __debug__

def floorroot(x,d):
    if x<2 or d==1:return x
    if d==2:return isqrt(x)
    a=1<<((x.bit_length()+d-1)//d)
    while True:
        b=((d-1)*a+x//(a**(d-1)))//d
        if b>=a:
            assert a**d<=x<(a+1)**d
            return a
        a=b

def exact_power(a,r):
    a,r=Q(a),Q(r)
    assert a>=0 and r>0
    u=Q(floorroot(a.numerator,r.denominator),floorroot(a.denominator,r.denominator))
    assert u**r.denominator==a
    return u**r.numerator

def bound(a,r,bits=168):
    a,r=Q(a),Q(r)
    assert a>=0 and r>0
    z=a**r.numerator
    d=r.denominator
    if d==1:return z,z
    c=1<<bits
    floor=floorroot((z.numerator<<(bits*d))//z.denominator,d)
    lo,hi=Q(floor,c),Q(floor+1,c)
    assert lo**d<=z<hi**d
    return lo,hi if lo**d!=z else lo

def scale(a,M):return [[a*t for t in row] for row in M]
def plus(A,B):return [[s+t for s,t in zip(x,y)] for x,y in zip(A,B)]
def minus(A,B):return plus(A,scale(-1,B))
def adj(A):return [list(row) for row in zip(*A)]
def mm(A,B):
    cols=adj(B)
    return [[sum(a*b for a,b in zip(row,col) if a and b) for col in cols] for row in A]
def I(n):return [[Q(i==j) for i in range(n)] for j in range(n)]
def Z(n):return scale(0,I(n))
def trace(A):return Q(sum(row[i] for i,row in enumerate(A)),2)
def embed(A,B):return [a+[-t for t in b] for a,b in zip(A,B)]+[b+a for a,b in zip(A,B)]
def phase(n):
    R,I0=I(n),Z(n)
    R[0][0],I0[0][0]=0,1
    R[1][1],I0[1][1]=Q(3,5),Q(4,5)
    U=embed(R,I0)
    assert mm(U,adj(U))==I(2*n)
    return U
def make(x,y,z,L,n=3,twist=False):
    A=Z(n)
    A[0][:3]=[Q(x),Q(y),Q(0)]
    A[1][2]=Q(L)
    A[2][:3]=[Q(y),Q(z),Q(0)]
    M=embed(A,Z(n))
    if twist:
        U=phase(n)
        M=mm(mm(U,M),adj(U))
        assert any(any(row[n:]) for row in M[:n]) or x==y==z==L==0
    return M

def spectral(G,sv,p):
    # Candidate singular values are checked by projection identities, including
    # zero/repeated spectra. Their order does not matter. No fitted eigenvectors.
    n=len(G)
    roots=[v*v for v in map(Q,sv)]+[Q(0)]*(n//2-3)
    assert G==adj(G) and len(roots)==n//2
    E=I(n)
    out=Z(n)
    total=Z(n)
    for lam in set(roots):
        R=E
        for mu in set(roots)-{lam}:
            R=scale(1/(lam-mu),mm(R,minus(G,scale(mu,E))))
        assert R==adj(R) and mm(R,R)==R and mm(G,R)==scale(lam,R)
        assert trace(R)==roots.count(lam)
        total=plus(total,R)
        out=plus(out,scale(exact_power(lam,Q(p)/2),R))
    assert total==E
    return out

def mean(M,sv,p):
    A=spectral(mm(adj(M),M),sv,p)
    B=spectral(mm(M,adj(M)),sv,p)
    assert trace(A)==trace(B)
    return scale(Q(1,2),plus(A,B))

def eigen(A):
    # Remove known padded zero rows. Newton identities give the characteristic
    # polynomial on the original three-dimensional complex space.
    n=len(A)//2
    assert A==adj(A) and all(not any(A[i]) and not any(A[i+n]) for i in range(3,n))
    T=trace(A)
    A2=mm(A,A)
    c2=(T*T-trace(A2))/2
    c3=(trace(mm(A2,A))-T*trace(A2)+c2*T)/3
    h=A[1][1]
    assert h**3-T*h**2+c2*h-c3==0
    s=T-h
    prod=c2-h*s
    assert prod>=0 and h>=0 and s>=0 and h*prod==c3
    l,u=bound(s*s-4*prod,Q(1,2),200)
    e=[(h,h),(max(Q(0),(s-u)/2),(s-l)/2),((s+l)/2,(s+u)/2)]
    assert all(0<=a<=b for a,b in e)
    return sorted(e)+[(Q(0),Q(0))]*(n-3)

def moment(A,p,q):   # F^q at finite q, F^p at infinity
    eig=eigen(A)
    if q is None:return max(a for a,b in eig),max(b for a,b in eig)
    r=Q(q)/p
    return sum(bound(a,r)[0] for a,b in eig),sum(bound(b,r)[1] for a,b in eig)
def minus_int(a,b):return a[0]-b[1],a[1]-b[0]
def show(bounds):
    with localcontext() as ctx:
        ctx.prec=22
        return tuple(str(Decimal(x.numerator)/Decimal(x.denominator)) for x in bounds)
def bracket(a):
    # Exact open interval endpoints on a 12-place decimal grid
    c=10**12
    l=a[0]*c//1-1
    h=a[1]*c//1+1
    assert Q(l,c)<a[0]<=a[1]<Q(h,c)
    return f'({l}/{c}, {h}/{c})'

p=Q(3,2)
L=1024
t=Q(15,4)
testsv=(4,Q(1,4),L)
for n,tw in [(3,False),(3,True),(5,True)]:
    M,N=[make(0,1,b,L,n,tw) for b in [t,-t]]
    mid=make(0,1,0,L,n,tw)
    assert plus(M,N)==scale(2,mid)
    A,B=[mean(X,testsv,p) for X in (M,N)]
    H=mean(mid,(1,1,L),p)
    # Sum has irrational Gram powers (factor 2^(3/2)). Evaluate independently
    # from the two diagonal sum Grams, using (2^p a)^(1/p)=2a^(1/p).
    GG=mm(adj(plus(M,N)),plus(M,N))
    QQ=mm(plus(M,N),adj(plus(M,N)))
    for G,d in [(GG,[4,4,4*L*L]),(QQ,[4,4*L*L,4])]:
        D=Z(n)
        for i,z in enumerate(d):D[i][i]=z
        assert G==embed(D,Z(n))
    h,k=Q(32769,2),Q(16384)+Q(1025,272)
    assert eigen(H)[:3]==[(Q(1),Q(1)),(h,h),(h,h)]
    assert eigen(A)==eigen(B)
    if not tw:
        assert A[:3]==[[Q(10,17),Q(63,68),Q(63,68),0,0,0],[Q(63,68),k,0,0,0,0],[Q(63,68),0,k,0,0,0]]
    e,f,c=[moment(X,p,1) for X in [A,B,H]]
    gap=minus_int(c,e)
    triangle=minus_int((2*c[0],2*c[1]),(e[0]+f[0],e[1]+f[1]))
    assert gap[0]>Q(193,2550)>Q(3,40)
    assert triangle[0]>Q(193,1275)>Q(3,20)
    assert gap[1]/n<Q(3,40)   # normalized trace changes the claimed margins
    assert trace(A)>trace(H)  # omitting the outer root reverses the sign
    print('trace',n,'complex conjugation',tw,'delta',bracket(gap),'triangle',bracket(triangle))
    if n==3 and not tw:print('endpoint and midpoint (printed approximations)',show(e),show(c))
assert Q(1,4)-Q(4,75)*(k-h)==Q(193,2550) and k-h==Q(889,272)
assert Q(10,17)**2 < Q(3,4)**3 and k>h>25**3
assert mean(Z(6),(0,0,0),p)==Z(6)
def check(p,q,log2L,r=4,y=None,control=False):
    p=Q(p)
    L=2**log2L
    t=Q(r)-Q(1,r)
    x,z=(t,0) if q is None or q>p else (0,t)
    sv=(r,Q(1,r),L)
    if y is None:
        A=make(x,1,z,L)
        B=make(-x,1,-z,L)
        C=make(0,1,0,L)
        a,b=Q(1,2),Q(1,2)
        vs=(sv,sv,(1,1,L))
    else:
        a,b=1/y,1-1/y
        A=make(0,y,0,L)
        B=make(x/b,0,z/b,L)
        C=make(x,1,z,L)
        vs=((y,y,L),(x/b,z/b,L),sv)
    assert a+b==1 and a>0 and b>0 and plus(scale(a,A),scale(b,B))==C
    f,g,h=[moment(mean(X,s,p),p,q) for X,s in zip([A,B,C],vs)]
    delta=minus_int(h,(max(f[0],g[0]),max(f[1],g[1])))
    if control:assert delta[1]<=0 or (q is None and delta[0]<=0<=delta[1]),delta
    else:assert delta[0]>0,(p,q,show(delta))
    print('control' if control else 'violation','p',p,'q',q if q else 'inf','L=2^',log2L,'tilt',t,'moment gap ≈',show(delta)[0])
for q in [1,Q(3,2),2,3,None]:check(2,q,10,control=True)
for p0 in [1,Q(3,2),3]:check(p0,p0,10,control=True)
for q in [Q(9,8),None]:check(1,q,80)
for q in [Q(95,64),Q(97,64),None]:check(Q(3,2),q,768)
for p0 in [Q(9,8),Q(15,8)]:
    for q in [1,Q(5,2),None]:check(p0,q,160,r=256)
for q in [1,Q(11,4),Q(13,4),None]:check(3,q,68,y=Q(5,4))
for q in [1,Q(39,10),Q(41,10),None]:check(4,q,336,y=Q(5,4))
print('PASS. Certified inequalities use integer and Fraction arithmetic only.')
