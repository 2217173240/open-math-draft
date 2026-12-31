"""Independent all-integer/rational stress tests. No solver code or third-party packages.

Use the original normalized finite sections, Horner's rule with positive
interval coefficients and *two* rather different probability laws.
For the implicit constant use an alternating beta expansion after integrating
by parts, rather than the positive series in the submitted package.
"""
from fractions import Fraction as Q
from functools import lru_cache

S=10**23
D=10**30
def up(a,b): return -(-a//b)
def decimal(a,scale=D):
    return '%d.%0*d'%(a//scale,len(str(scale))-1,a%scale)
def showpair(a,b,scale=D):return '('+decimal(a,scale)+', '+decimal(b,scale)+')'
def beta_sign(d,m):
    # sign of u Int_0^1 e^{-u(1-x)} x^{-d}dx - 1
    # = sign of d Int_0^1(e^{ux}-1)x^{-1-d}dx - 1.
    # Term m>=1 has absolute value u^m/prod_{k<=m}(k-d).
    # Once u < j+1-d, adjacent partial sums S_{j-1},S_j enclose the value
    # when u <= j-d: next term < current term and subsequent terms decrease.
    assert 0<d<1 and m>=0
    if not m:return -1
    n0=m*d.denominator
    prev=tot=-1
    numer=1
    for j in range(1,200):
        divisor=D*(j*d.denominator-d.numerator)
        numer*=n0
        prev=tot*divisor
        tot=prev+(numer if j%2 else -numer)
        if n0<=divisor and min(prev,tot)>0:return 1
        if n0<=divisor and max(prev,tot)<0:return -1
    raise ArithmeticError('beta expansion insufficient')
def implicit(d):
    c=(1-d)/d
    a,b=0,min(24*D,up(c.numerator*D,c.denominator))
    assert beta_sign(d,a)<0<beta_sign(d,b)
    while b-a>1:
        m=(a+b)//2
        if beta_sign(d,m)<0:a=m
        else:b=m
    assert 0<a<b<c*D and beta_sign(d,a)<0<beta_sign(d,b)
    assert Q(b,D)+(1-d)*Q(b,D)**2/(2*(2-d))<c
    return a,b

@lru_cache(None)
def inverse(k,d):
    # certify the floor of S*k^(-d) by exact integer comparisons
    assert k>=1 and d>0
    p,q=d.numerator,d.denominator
    goal=S**q//k**p
    lo,hi=0,S+1
    while hi-lo>1:
        m=(hi+lo)//2
        if m**q<=goal:lo=m
        else:hi=m
    assert lo**q*k**p<=S**q < hi**q*k**p
    return lo,hi
@lru_cache(None)
def normalization(d,M=4096):
    # Enclose the *single infinite normalizer*, independently of n.
    # Monotonicity gives Int_{M+1}^infty <= remainder <= Int_M^infty.
    a=b=0
    for k in range(1,M+1):
        l,h=inverse(k,d)
        a+=l//k
        b+=up(h,k)
    return (a+inverse(M+1,d)[0]*d.denominator//d.numerator,
            b+up(inverse(M,d)[1]*d.denominator,d.numerator))
def zeta_weights(d,n):
    z0,z1=normalization(d)
    return [(S*inverse(k,d)[0]//(k*z1),up(S*inverse(k,d)[1],k*z0)) for k in range(1,n+1)]
def difference_weights(d,n):
    return [(inverse(k,d)[0]-inverse(k+1,d)[1],inverse(k,d)[1]-inverse(k+1,d)[0]) for k in range(1,n+1)]
def finite(weights):
    # All weights scaled by S. Test n(a-1)=m/P, hence z=1+m/(nP).
    n=len(weights)
    assert all(0<a<=b for a,b in weights)
    P=10**8
    def compare(m):
        lo=hi=0
        for a,b in reversed(weights):
            lo=(lo+a)*(n*P+m)//(n*P)
            hi=up((hi+b)*(n*P+m),n*P)
        return lo,hi
    assert compare(0)[1]<S
    def bisect(i):
        # First crossing for lower (i=0) or upper (i=1) Horner estimate.
        l,r=0,P
        while compare(r)[i]<=S:r*=2
        while r-l>1:
            m=(r+l)//2
            if compare(m)[i]>S:r=m
            else:l=m
        return l,r
    lo,hi=bisect(1)[0]-1,bisect(0)[1]
    assert 0<lo<hi and compare(lo)[1]<S<compare(hi)[0]
    z0,z1=map(sum,zip(*weights))
    m0=sum(k*a for k,(a,b) in enumerate(weights,1))
    m1=sum(k*b for k,(a,b) in enumerate(weights,1))
    r0=n*P*(S-z1)//m1
    r1=up(n*P*(S-z0),m0)
    assert 0<r0<r1
    if n>1:assert hi<r0
    else:assert max(lo,r0)<min(hi,r1)  # θ_1=R_1, exactly
    return (lo,hi,r0,r1)
def check():
    print('Alternating beta integral enclosures with 30 decimal places')
    for d in map(Q,['1/1000000','1/10000','1/100','1/16','1/3','1/2','2/3','15/16','99/100','9999/10000','999999/1000000']):
        a,b=implicit(d)
        if d==Q(1,2):assert 854032656598*10**18<=a<b<=854032656599*10**18
        print('d=%s u in %s c=%s'%(d,showpair(a,b),(1-d)/d))
    print('Normalized Horner enclosures. MK uses the difference-of-tails law with the same cutoff.')
    P=10**8
    for d in map(Q,['1/16','1/3','1/2','2/3','15/16','1']):
        z0,z1=normalization(d)
        assert S<z0<z1 and S<d*z0
        print('d=%s Z in %s'%(d,showpair(z0,z1,S)))
        for n in [1,2,3,32,256]:
            lo,hi,r0,r1=finite(zeta_weights(d,n))
            am,bm,_,_=finite(difference_weights(d,n))
            assert bm<lo or hi<am
            if n==1:assert lo*S<(z1-S)*P and hi*S>(z0-S)*P
            if d==Q(1,2) and n==256:assert hi<P<r0
            if d==Q(15,16) and n==256:assert lo>P*(1-d)/d
            print(' n=%3d  nθ %s  nR %s  MK nθ %s'%(n,showpair(lo,hi,P),showpair(r0,r1,P),showpair(am,bm,P)))
        # With section-wise normalization the root is 1 at every n.
        # With no normalization at all the section exceeds 1 at z=1 for n>=2.
        raw=[Q(inverse(k,d)[0],S*k) for k in range(1,4)]
        assert raw[0]==1 and sum(raw)>1 and sum(x/sum(raw) for x in raw)==1
    # δ=0 cannot normalize: each dyadic block of the harmonic series adds >= 1/2.
    for j in range(1,13):assert Q(2**(j-1),2**j)==Q(1,2)
    print('PASS. Endpoint and alternate laws are controls, not instances of the theorem.')
if __name__=='__main__':check()
