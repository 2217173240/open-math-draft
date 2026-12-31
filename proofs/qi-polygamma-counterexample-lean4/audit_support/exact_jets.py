"""Independent finite tests for Qi 12.1. Python 3.9+, standard library, no files or inputs.

For y integer and k positive, expand the ORIGINAL remainder at y*(1-z).
After multiplication by the power normalization, the n-th log coefficient
times n is (-1)^n f^(n)(y)*y^n/(n-1)! for f=-log T. Only rational bounds
decide signs. See the accompanying audit for the derivation and tail proof.
"""
from fractions import Fraction as Q
from math import comb, factorial
import sys

if not __debug__:
    sys.exit("Run without -O so all certificate checks are active.")

# Every interval is a pair of integer numerators over the same positive P.
P = 10**120
ZERO = (0, 0)

def up(n, d):
    assert d > 0
    return -((-n)//d)

def add(a,b):
    return a[0]+b[0],a[1]+b[1]

def scale(a,r):
    r=Q(r)
    v,w=sorted((r.numerator*a[0],r.numerator*a[1]))
    return v//r.denominator,up(w,r.denominator)

def point(r):
    return scale((P,P),r)

def multiply(a,b):
    v=[x*y for x in a for y in b]
    return min(v)//P,up(max(v),P)

def divide(a,b):
    assert b[0]>0
    return min(x*P//y for x in a for y in b),max(up(x*P,y) for x in a for y in b)

def show(a,d=12):
    assert a[0]<=a[1]
    h=P//10**d
    return f'[{a[0]//h}, {up(a[1],h)}] / 10^{d}'

def moment(y,p,M):
    """Enclose sum_{q>=0} (y/(y+q))^p using M+1 terms and a two-sided integral."""
    assert p>=2 and y>0 and M>=1
    v=P*y**p
    floor_sum=sum(v//(y+q)**p for q in range(M+1))
    lo=v//((p-1)*(y+M+1)**(p-1))
    hi=up(v,(p-1)*(y+M)**(p-1))
    return floor_sum+lo,floor_sum+(M+1)+hi

def c(k,n):
    B={2:Q(1,6),4:Q(-1,30)}
    return B[2*n]*factorial(2*n+k-1)/factorial(2*n)

def jet(k,m,y,N,M):
    assert k>=1 and m in (0,1) and y>=1
    p=k+1
    a=k+2*m+2
    # Coefficients of the scaled positive polygamma series, before multiplication
    # by (1-z)^a. The sign (-1)^(k-1) has canceled the derivative sign.
    A=[scale(moment(y,p+i,M),comb(k+i,i)) for i in range(N+1)]
    C=Q(factorial(k)*y**(2*m+1),1)/c(k,m+1)
    subs=[(2*m+2,Q(y,k)),(2*m+1,Q(1,2))]
    subs += [(2*(m+1-j),c(k,j)/(factorial(k)*y**(2*j-1))) for j in range(1,m+1)]
    T=[]
    for i in range(N+1):
        v=ZERO
        for j in range(min(i,a)+1):
            v=add(v,scale(A[i-j],(-1)**j*comb(a,j)))
        for degree,coef in subs:
            v=add(v,point(-coef*(-1)**i*comb(degree,i)))
        T.append(scale(v,C))
    assert 0<T[0][0]<=T[0][1]<P
    return T,log_jet(T)

def log_jet(T):
    # T*(-log T)' = -T'. L_i = i [z^i](-log T), independent of the constant term.
    L=[ZERO]
    for i in range(1,len(T)):
        v=scale(T[i],-i)
        for j in range(1,i):
            v=add(v,scale(multiply(L[j],T[i-j]),-1))
        L.append(divide(v,T[0]))
    return L

def transformed(L):
    """Test log Phi(s) for Phi(s)=T(s^(-1/2)); take s=y^-2*(1-v).
    Then z=1-(1-v)^(-1/2), whose positive-degree coefficients are negative.
    Return n [v^n] log Phi. Constants are immaterial to positive orders.
    """
    N=len(L)-1
    z=[Q(0)]+[-Q(comb(2*i,i),4**i) for i in range(1,N+1)]
    power=[Q(1)]+[Q(0)]*N
    U=[ZERO]*(N+1)
    for j in range(1,N+1):
        power=[sum((power[i-r]*z[r] for r in range(1,i+1)),Q(0)) for i in range(N+1)]
        for i in range(j,N+1):
            U[i]=add(U[i],scale(L[j],-Q(i,j)*power[i]))
    return U

def finite_tests():
    # Smallest positive k, odd/even k, an empty sum, and one negative Bernoulli normalizer.
    for k,m,y in [(1,0,1),(2,0,2),(3,0,3),(3,1,3),(20,0,20),(30,1,30)]:
        T,L=jet(k,m,y,8,2048)
        assert all(v[0]>0 for v in L[1:])
        print(f'k={k}, m={m}, y={y}: 0<T<1 and all signs 1..8 positive')
    T,L=jet(100,0,100,36,400)
    print('k=100 m=0 y=100, T =',show(T[0]))
    for n in range(32,37):
        print('scaled signed derivative',n,show(L[n]))
    assert all(v[0]>0 for v in L[1:33]+L[36:])
    assert all(v[1]<0 for v in L[33:36])
    assert -25*P<1000*L[34][0]<=1000*L[34][1]<-24*P
    assert L[34][1]-L[34][0]<P//10**20
    # A shift in the exponent changes all n*[z^n] by exactly that shift.
    assert add(L[34],point(1))[0]>0
    # Overlap with a second truncation, and explicitly distinguish the square variable.
    U,V=jet(100,0,100,36,500)
    assert all(max(a,c)<=min(b,d) for (a,b),(c,d) in zip(T+L,U+V))
    W=transformed(V)
    assert all(v[0]>0 for v in W[1:])
    print('scaled sign for log Phi at s=1/10000, n=34',show(W[34],51))
    print('All square-variable log signs 1..36 positive, unlike the original variable.')

def limit_tests():
    # Taylor expansion of H(1-z). E=exp(-1/(1-z)) satisfies (1-z)^2 E'=-E.
    # Bracket exp(-1) between successive alternating-series sums.
    lo=sum((Q((-1)**j,factorial(j)) for j in range(81+1)),Q(0))
    hi=lo+Q(1,factorial(82))
    E=[(point(lo)[0],point(hi)[1])]
    for n in range(34):
        v=scale(E[n],2*n-1)
        if n:
            v=add(v,scale(E[n-1],1-n))
        E.append(scale(v,Q(1,n+1)))
    # (1-E)G=1+E
    G=[]
    d=add(point(1),scale(E[0],-1))
    for i in range(35):
        v=add(E[i],point(int(i==0)))
        for j in range(1,i+1):
            v=add(v,multiply(E[j],G[i-j]))
        G.append(divide(v,d))
    G[0]=add(G[0],point(-2))
    G[1]=add(G[1],point(2))
    H=[scale(add(x,scale(y,-1)),6) for x,y in zip(G,[ZERO]+G)]
    assert 0<H[0][0]<=H[0][1]<P
    L=log_jet(H)
    assert L[34][1]<-P//4
    print('x=1, scaled signed derivative 34 of -log H',show(L[34]))
    # Bound the actual product at a positive rational x, using pi in (3,22/7).
    # For w=i/(4*pi) or i/(2*pi), exp(-1/w)=1. The exponential is 1-Lipschitz
    # on the closed left half-plane by integration on line segments. It gives
    # |1-exp(-1/(x+w))| <= x/(|w| |x+w|) <= x/|w|^2.
    x=Q(1,100000)
    assert 4*Q(22,7)<13 and x+Q(1,6)<1
    def bound(j):
        b=Q(j,13)
        # |(1+E)/(1-E) - 2(x+w)| >= 2/|1-E| - 1 - 2|x+w|
        assert 2*b*b/x>3
        return 6*b*(2*b*b/x-3)
    prod=(6*x*(1-2*x))**3 * bound(1)**4 * bound(2)**2
    assert prod>1
    print('x=1/100000, strict integer lower bound on three-point product',prod.numerator//prod.denominator)

def supplement():
    # Different estimates for the separate m=11 density, independent of the jet check.
    # The j=4 sine also vanishes. Peel j=2 before bounding the local norm.
    a,N=10**32,10**300
    assert a==(10**16)**2 and N==(10**150)**2 and a-24>0
    def tail(p,d):
        return Q(1,d**p)+Q(1,(p-1)*d**(p-1))
    assert Q(22,7)*8<26 and Q(433,500)**2<Q(3,4)
    assert (1+tail(23,2))*Q(a,a-1)+1<5 and 2+Q(1,a)<3
    D=Q(26**2+2*(1+26),2*10**16)
    B=Q(3,2*2**24)+tail(23,3)+D
    lead=Q(8,3)*Q(433,500)/(3**24*(1+tail(24,2)))
    assert 26*B<1
    # Each convolution term (including the 1/d) is <= B^d 26^(d-1)/d!.
    rest=Q(13)*B**2/(1-Q(26,3)*B)+tail(23,5)+D
    # z=10*t*/N < 1/4, so -log(1-z) <= (4/3)z. sqrt(mgf) < exp(174).
    assert 4*260<N and Q(2*260,3)<174 and 3**174<10**84
    smear=Q(26*(1+6*10**84),10**150)
    margin=lead-rest-smear
    assert margin>Q(8,10**12)
    print('m=11 supplementary lower bound on -E[w(Z)]',show(point(margin),17))
    print('PASS. Two non-Lean calculations. No floating-point sign decisions.')

if __name__=='__main__':
    finite_tests()
    limit_tests()
    supplement()
