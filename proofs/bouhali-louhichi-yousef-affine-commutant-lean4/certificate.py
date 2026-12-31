#!/usr/bin/env python3
"""A rational enclosure certificate for m=3, N=5, b1 != 0.
Only standard-library integer arithmetic participates in the checks.
For derivation and a proof of the explicit truncation bounds see paper/.
"""
from fractions import Fraction as F
from math import comb
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING

S = 10**24
K = 2048
M = 3*K + 6

def down(a,b):
    return a//b

def up(a,b):
    return -((-a)//b)

class I:
    __slots__=("lo","hi")

    def __init__(self,a,b):
        assert a<=b
        self.lo=a
        self.hi=b

    def __add__(self,y):
        y=interval(y)
        return I(self.lo+y.lo,self.hi+y.hi)

    __radd__=__add__

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __sub__(self,y):
        return self+-interval(y)

    def __rsub__(self,y):
        return -self+y

    def __mul__(self,y):
        y=interval(y)
        p=[a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(down(min(p),S),up(max(p),S))

    __rmul__=__mul__

    def __truediv__(self,y):
        y=interval(y)
        assert y.lo*y.hi>0
        pairs=[(a,b) for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(down(a*S,b) for a,b in pairs),max(up(a*S,b) for a,b in pairs))

    def __repr__(self):
        with localcontext() as ctx:
            ctx.prec=12
            ctx.rounding=ROUND_FLOOR
            a=Decimal(self.lo)/S
            ctx.rounding=ROUND_CEILING
            b=Decimal(self.hi)/S
        return f"[{a}, {b}]"

    def inside(self,a,b):
        assert F(a)<F(self.lo,S)<=F(self.hi,S)<F(b), (a,self,b)

def interval(y):
    if isinstance(y,I):
        return y
    assert isinstance(y,(int,F))
    y=F(y)*S
    return I(down(y.numerator,y.denominator),up(y.numerator,y.denominator))

def symmetric(r):
    assert isinstance(r,F) and r>=0
    return I(-interval(r).hi,interval(r).hi)

def D(n,x):
    return interval(F(-n,(x+1)*(x+n+1)))

def initial_H(n,x):
    # R_n=S_n/S_3. Expand reciprocals at t=1 with u=1-t and
    # a=u-u^2/3. Use 1+a+a^2+a^3 and bound R_n*a^4 by 2*u^4.
    def beta(i,k):
        return F(1,(i+1)*comb(i+k+1,k))
    p=sum(F((-1)**b*comb(j,b),3**(b+1))*beta(x+i,j+b)
          for i in range(n) for j in range(4) for b in range(j+1))
    return -interval(p)+I(-interval(2*beta(x,4)).hi,0)

def tail_table(term,init):
    vals=[None]*(M+3)
    for x in range(M,M+3):
        vals[x]=init(x)
    for x in reversed(range(M)):
        vals[x]=term(x)+vals[x+3]
    return vals

def H(n):
    return tail_table(lambda x:D(n,x),lambda x:initial_H(n,x))

def delta(r,x):
    return (sum(r(y)-r(y+1) for y in range(x,x+3*K,3))
            +symmetric(F(100,54*(K-1)**2)))

def L(q,f,x):
    return interval(F(x-1,x+1))*(f[x-1]-f[x])+2*D(q+1,x)*f[x]

def det(a,b,c,d):
    return a*d-b*c

def main():
    one=[interval(1)]*(M+3)
    h2,h4,h5=map(H,(2,4,5))
    a,b,p,d,e,r=(delta(lambda y:L(0,f,y),x)
                 for x in (1,2) for f in (one,h4,h5))
    den=det(a,b,d,e)
    print("trace rows",a,b,p,"\n          ",d,e,r)
    print("trace determinant",den)
    den.inside("0.0127","0.0128")
    u=det(-2*p,b,-2*r,e)/den
    v=det(a,-2*p,d,-2*r)/den
    print("u",u,"v",v)
    u.inside("0.084","0.085")
    v.inside("-2.087","-2.085")
    # Take deltas before linear combination to avoid interval dependency.
    d0,d4,d5=(delta(lambda y:D(1,y)*f[y],1) for f in (one,h4,h5))
    ell=delta(lambda y:L(1,h5,y),1)
    c=-(d0*u+d4*v+2*d5+ell)/(2*(h2[1]-h2[2]))
    print("q=1 row",d0,d4,d5,ell,2*(h2[1]-h2[2]))
    print("c",c)
    c.inside("0.934","0.936")
    # J=sum D_2 H_5, 0 <= J(x) <= 4/(x+1)^2.
    j=tail_table(lambda x:D(2,x)*h5[x],
                 lambda x:I(0,interval(F(4,(x+1)**2)).hi))
    def X(y):
        return D(-1,y)*(c*(h2[y]-h2[1])+j[y]-j[1])
    def Y(y):
        return L(-1,h4,y)
    X2,Y2,X3,Y3=(delta(f,x) for x in (2,3) for f in (X,Y))
    final=det(X2,Y2,X3,Y3)
    print("q=-1 rows",X2,Y2,"\n         ",X3,Y3)
    print("q=-1 determinant",final)
    final.inside("0.00002","0.000024")
    print("All rational interval checks passed.")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are active")
    main()
