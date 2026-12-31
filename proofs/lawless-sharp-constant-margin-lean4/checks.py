"""Exact regression checks for the source normalization, both certificates and the radius formula.
Standard Python only. No calls to the author or Wave 9e scripts.
"""
from fractions import Fraction as Q
from math import comb, factorial, prod

assert __debug__

def add(x,y):return x[0]+y[0],x[1]+y[1]
def mul(x,y):return x[0]*y[0]-x[1]*y[1],x[1]*y[0]+x[0]*y[1]
def sc(c,x):return c*x[0],c*x[1]
def norm(x):return x[0]**2+x[1]**2
def inv(x):
    assert norm(x)
    return Q(x[0],norm(x)),-Q(x[1],norm(x))
one=(1,0);zero=(0,0)
def power(x,j):
    u=one
    for _ in range(j):u=mul(u,x)
    return u
def ev(coeff,x):
    u=zero
    for a in reversed(coeff):u=add(mul(x,u),(a,0))
    return u
def newton(v):
    """Recover ordinary monomial coefficients from samples at 0, ..., degree."""
    out=[Q(0)]*len(v); p=[Q(1)]
    while v:
        for i,c in enumerate(p): out[i]+=c*v[0]
        d=len(p)
        p=[(a-(d-1)*b)/d for a,b in zip([Q(0)]+p,p+[Q(0)])]
        v=[y-x for x,y in zip(v,v[1:])]
    return out
def u(m,k):
    n=m+k
    return [Q(comb(k,j),comb(n,j))*Q(n,k)**j for j in range(k+1)]
def cleared_sample(k,e,M,T):
    # T=t^2. Arithmetic (a,b) denotes a+ibt; the product uses (it)^2=-T.
    n=k+1+M; den=k*(n-1)
    C=k**k*prod(n-i for i in range(1,k))
    a=b=0
    for c in u(M+1,k):
        a,b=a+T*b+C*c,b-a
    return (1+T)**e*(den*(a*a+T*b*b)-C*C*(den*(2+T)+2*(M+1))*(1+T)**(k-1))

for k,e in enumerate([0,0,0,0,1,1,2,3],2):
    # Degrees ≤ 2k-1 in M and ≤ k+e in T from the cleared formula.
    rows=[newton([cleared_sample(k,e,M,T) for T in range(k+e+1)]) for M in range(2*k)]
    coeff=[newton(list(col)) for col in zip(*rows)]
    assert min(map(min,coeff))>=0 and coeff[0][0]>0
    print('Wave 9e small degree',k,'positive terms',sum(x>0 for row in coeff for x in row))

gaps=[]
for i in range(50,550):
    a=Q(i,1000);b=a+Q(1,1000)
    v=Q(471,200)*a
    t=Q(1)
    for j in range(10,0,-1):t=1-v*t/j
    h=1-t; W=h
    def cos4(x):return 1-x*x*(12-x*x)/24
    for j in range(1,10):
        if (j+1)*a>=Q(11,7):continue
        deficit=cos4((j+1)*a)*cos4(a)**(j+1)-t
        if deficit<=0:continue
        den=1-j*min(b,Q(1,9))
        assert den>0
        W-=min(Q(j,10),j*b*b/den)*deficit
    S=b*(1-b*b*(20-b*b)/120)
    gap=W*W-S*S*(11-6*S*S)/5
    assert W>0 and gap>0
    gaps.append((gap,i))
print('Wave 9e cells',len(gaps),'least gap at',min(gaps)[1],'floor(gap * 1e8)',int(min(gaps)[0]*10**8))

def bernstein(l,a,b):
    # x^(-2) Re(z^l) expanded from z=x+i sqrt(x(1-x)).
    d=l-2
    for i in range(d+1):
        q=Q(comb(d,i),2)
        for j in range(l//2+1):
            for h in range(d-j+1):
                if 0<=i-h<=j:
                    q-=(-1)**j*comb(l,2*j)*comb(d-j,h)*comb(j,i-h)*a**(d-j-h)*b**h*(1-a)**(j-i+h)*(1-b)**(i-h)
        assert q>=0
for l in range(5,9):
    for i in range(73):bernstein(l,Q(i,100),Q(i+1,100))
    pts=[0]+([Q(3,16)] if l==5 else [])+[Q(3,8),Q(3,4)]
    for a,b in zip(pts,pts[1:]):bernstein(l,a,b)
print('Bernstein intervals verified, 292 original and 9 new')

for lo,hi,c,b3,limits in [('0.1','0.25','2','5',[86,118,136,93,69,8]),
 ('0.25','0.4','1.74','4.5',[119,97,42,0,0,0]),('0.4','0.5','1.55','4',[89,0,0,0,0,0])]:
    lo,hi,c,b3=map(Q,(lo,hi,c,b3))
    assert sum((3*hi)**j/factorial(j) for j in range(7))*(1-c*hi)>=1
    for j,T in enumerate(limits,1):
        b=Q(5,2) if j==1 else b3 if j==2 else Q(2,5)*(j+1)**2
        x=min(hi,max(lo,2*c/(3*b)))
        assert j*Q(5,4)**(j-1)*x*x*max(0,c-b*x)<=Q(T,1000)
    assert c-Q(sum(limits),1000)>=Q('1.46')
print('Three caps and 18 exact deficit bounds verified')

def squared(c,r,x):
    # Real part recurrence with x=Re(w).
    pp=[1,x]
    for j in range(2,len(c)):pp.append(2*x*pp[-1]-r*r*pp[-2])
    return sum(a*b*r**(2*min(i,j))*pp[abs(i-j)] for i,a in enumerate(c) for j,b in enumerate(c))
def primitive(m,k,w):
    return ev([0]*(m+1)+[Q((-1)**j*comb(k,j),m+j+1) for j in range(k+1)],w)
count=poles=0
for N in range(2,11):
    for m in range(1,N):
        k=N-m
        f=lambda l:[Q(comb(l,i),comb(N,i)) for i in range(l+1)]
        L=[sum(f(k)[j]*comb(k-j,i-j)*(-1)**(k-i) for j in range(i+1)) for i in range(k+1)]
        assert ev(L,one)==(Q(1,comb(N,k)),0)
        U=u(m,k)+[0,0]
        assert U[0]==U[1]==1 and 1-U[2]==Q(m,k*(N-1))
        for r in map(Q,[0,'1/10','1/2',1,'13/10',2,8]):
            for t in [None,Q(0),Q(1,9),Q(1,2),Q(1),Q(2),Q(-3)]:
                w=(-r,0) if t is None else (r*(1-t*t)/(1+t*t),2*r*t/(1+t*t))
                D=1+r*r-2*w[0]
                assert D==norm(add(w,(-1,0)))
                if not D:
                    poles+=1; assert w==one and squared(L,r,w[0])>0; continue
                wp=mul(w,inv(add(w,(-1,0))))
                X=ev(f(k),wp);Y=ev(f(m),w)
                assert squared(L,r,w[0])==norm(X)*D**k and squared(f(m),r,w[0])==norm(Y)
                z=sc(Q(k,N),wp)
                assert ev(U,z)==X
                masses=[a-b for a,b in zip(U,U[1:])]
                assert mul(add(one,sc(-1,z)),X)==add(one,sc(-1,ev([0]+masses,z)))
                if r:
                    a=inv(w);b=add(one,sc(-1,a))
                    fp=mul(power(a,m),power(b,k));p=primitive(m,k,a)
                    assert mul(mul(a,fp),X)==sc(N+1,p)
                    assert mul(mul(b,fp),Y)==sc(N+1,add(primitive(m,k,one),sc(-1,p)))
                count+=1
print('Exact complex normalization and Abel tests',count,'pole tests',poles)
