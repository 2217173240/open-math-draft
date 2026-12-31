#!/usr/bin/env python3
"""Independent exact check. Python 3.9+, no imports from the proof package.

python3 -B check.py                         # standalone
python3 -B check.py ../Solution_Full.lean   # also compare every supplied box

Each integration uses the polynomial Q_l(t) determined by
  (1+t+t^2)Q_l(t) = 1 - (-1/27)^l (1-t)^(6l).
The code checks the polynomial identity coefficient by coefficient.
For positive moment data F(x)=int t^x dmu, with no atom at 1,
  sum_{k>=0}(F(x+3k)-F(x+3k+1)) = int t^x/(1+t+t^2) dmu.
The resulting absolute error is <= F(x)/27^l. Products of moments
are moments of products of the underlying [0,1] variables. The factors
1/x, 1/(x+1), G_n and K allow a density t^(-1), harmless for x>=1.
P_n=-H_n and Q2log are moments of S_n/S_3 and -log(t)*S_2/S_3.
All are positive. J=(P_2^2+Q2log)/2 by differencing at step 3:
P_5=P_2+1/(x+3), P_2(x)-P_2(x+3)=a-b for a=1/(x+1), b=1/(x+3).
Q2log has step a^2-b^2. Half the sum of the two steps is
(a-b)*(P_2+b), and both functions vanish at infinity. No backward
tail recurrence, sampled quadrature or floating-point decision is used.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled")

def ball(v):
    return v if isinstance(v, Ball) else Ball(v)

class Ball:
    """Exact rational midpoint and absolute error."""
    def __init__(self, mid, err=0):
        self.mid, self.err = F(mid), F(err)
        assert self.err >= 0
    def __neg__(self):
        return Ball(-self.mid,self.err)
    def __add__(self,o):
        o=ball(o)
        return Ball(self.mid+o.mid,self.err+o.err)
    __radd__=__add__
    def __sub__(self,o):
        return self + (-ball(o))
    def __rsub__(self,o):
        return -self + o
    def __mul__(self,o):
        o=ball(o)
        return Ball(self.mid*o.mid,abs(self.mid)*o.err + abs(o.mid)*self.err + self.err*o.err)
    __rmul__=__mul__
    def __truediv__(self,o):
        o=ball(o)
        assert abs(o.mid)>o.err
        return self*Ball(1/o.mid,o.err/(abs(o.mid)*(abs(o.mid)-o.err)))
    def inside(self,a,b):
        assert F(a) < self.mid-self.err <= self.mid+self.err < F(b), (self,a,b)
    def positive(self):
        assert self.mid>self.err
    def __repr__(self):
        scale=10**15
        def fmt(k):
            s=str(abs(k)).zfill(16)
            return ("-" if k<0 else "")+s[:-15]+"."+s[-15:]
        return "["+fmt((self.mid-self.err)*scale//1)+", "+fmt(-((self.err-self.mid)*scale//1))+"]"

def reciprocal(l):
    d=6*l
    q=[0]*(d+1)
    for i in range(d+1):
        q[i]=(27**l if i==0 else 0)-(-1)**(i+l)*comb(d,i)-q[i-1]-q[i-2]
    assert q[-1]==q[-2]==0
    for i in range(d+1):
        assert q[i]+q[i-1]+q[i-2]+(-1)**(i+l)*comb(d,i)==(27**l if i==0 else 0)
    return q[:-2]

L,H=12,30
outer,inner=reciprocal(L),reciprocal(H)

@lru_cache(None)
def moment(x,power):
    assert x>=0 and power in (1,2)
    # Integral t^x or t^x*(-log t) against the approximating polynomial.
    approx=sum(F(a,(x+j+1)**power) for j,a in enumerate(inner))/27**H
    return Ball(approx,F(1,(x+1)**power * 27**H))

@lru_cache(None)
def P(n,x):
    return sum(moment(x+i,1) for i in range(n))

@lru_cache(None)
def J(x):
    return (P(2,x)*P(2,x)+moment(x,2)+moment(x+1,2))/2

def d(n,x):
    return F(1,x+1)-F(1,x+n+1)

@lru_cache(None)
def kernels(x):
    assert x>=1
    u,v=P(4,x),P(5,x)
    g,h=P(4,x-1)-u,P(5,x-1)-v
    k,b=F(1,x*(x+1)),F(2,x+1)
    return tuple(map(ball,[d(1,x),d(2,x),d(1,x)*u,d(1,x)*v,d(2,x)*v,
                           g,b*g,h,b*h,k,k*P(2,x),k*J(x)]))

@lru_cache(None)
def residue(x,i):
    f=kernels(x)[i]
    f.positive()
    a=sum(c*kernels(x+j)[i] for j,c in enumerate(outer))/27**L
    return a+Ball(0,(f.mid+f.err)/27**L)

def check_exception():
    R=[[residue(x,i) for i in range(12)] for x in (1,2,3)]
    for x,rs in enumerate(R,1):
        print("x =",x,"  residues 0..11")
        for i,b in enumerate(rs):
            b.positive()
            print(" ",i,b)
    def trace(r):
        return -2*r[0],2*r[2]+r[6]-r[5],2*r[3]+r[8]-r[7]
    a,b,p=trace(R[0])
    h,k,r=trace(R[1])
    den=a*k-b*h
    den.inside("0.0127","0.0128")
    # Eliminate by the first pivot, then back substitute.
    v=2*(h*p/a-r)/(k-h*b/a)
    u=(-2*p-b*v)/a
    t=R[0]
    c=(-t[0]*u+t[2]*v+2*t[3]+2*t[4]+t[8]-t[7])/(2*t[1])
    u.inside("0.084","0.085")
    v.inside("-2.087","-2.085")
    c.inside("0.934","0.936")
    def last(t):
        return P(2,1)*t[9]-t[10],J(1)*t[9]-t[11],t[5]-t[6]
    X,Z,Y=last(R[1])
    U,W,V=last(R[2])
    dx,dz=X*V-U*Y,Z*V-W*Y
    dx.positive()
    (dz-dx).positive()
    cn,cd=2*t[1]*den*c,2*t[1]*den
    cn.positive()
    (cd-cn).positive()
    determinant=(c*X-Z)*(-V)-(c*U-W)*(-Y)
    determinant.inside("0.00002198","0.00002228")
    for name,q in zip(("det T12","u","v","c","cNum","cDen","detX","detZ","det E","c forced by last pair"),
                      (den,u,v,c,cn,cd,dx,dz,determinant,dz/dx)):
        print(name,q)
    return R

def check_grid(lean,rows):
    # Read literal data only, never execute Lean or generator code here.
    raw=Path(lean).read_text(encoding="utf-8")
    grid=raw.split("private def slab0 ",1)[1].split("private theorem init_table",1)[0]
    flip=grid.split("def table ",1)
    assert list(map(int,re.findall(r"slab(\d+) x",flip[1])))==list(range(31))
    ranges=list(map(int,re.findall(r"if x < (\d+) then",grid)))
    assert sorted(ranges)==list(range(1,248))
    def walk(start,stop):
        if stop-start==1: return []
        mid=(start+stop)//2
        return [mid]+walk(start,mid)+walk(mid,stop)
    assert ranges==sum((walk(x,x+8) for x in range(0,248,8)),[])+[8*i for i in walk(0,31)]
    pairs=[list(map(int,re.findall(r"\d+",s))) for s in grid.splitlines() if s.strip().startswith("⟨⟨")]
    assert len(pairs)==248 and all(len(r)==8 for r in pairs)
    scale=10**15
    for x,bounds in enumerate(pairs):
        vals=P(2,x),P(4,x),P(5,x),J(x)
        for a,b,val in zip(bounds[::2],bounds[1::2],vals):
            val.inside(F(a,scale),F(b,scale))
    slots=re.findall(r"theorem row_(\d+)_(\d+) : \(Box.mk (\d+) (\d+)\).Holds \(residue \(kernel (\d+)\) (\d+)\)",raw)
    assert len(slots)==len(set(t[:2] for t in slots))==24
    for x,i,a,b,j,y in slots:
        assert (x,i)==(y,j)
        rows[int(x)-1][int(i)].inside(F(int(a),scale),F(int(b),scale))
    seeds=re.findall(r"theorem seed_(\d+) : \(Box.mk (\d+) (\d+)\)",raw)
    assert len(seeds)==2
    for i,a,b in seeds:
        ({"0":P(2,1),"3":J(1)}[i]).inside(F(int(a),scale),F(int(b),scale))
    print("Checked grid routing, 248 x 4 moment enclosures, 24 residue intervals and two seeds.")

def check_columns():
    # Start from disk monomials, integrating z^a conjugate(z)^b r^p (log r)^q directly.
    def proj(x,a,b,p=0,q=0):
        y=x+a-b
        return (0,0) if y<1 else (y,F(2*y*(-1)**q,(2*x+2*a+p)**(q+1)))
    def add(col,j,v):
        if j>0 and v: col[j]=col.get(j,0)+v
    def apply(col,op):
        w={}
        for j,a in col.items():
            for k,b in op(j).items(): add(w,k,a*b)
        return w
    count=bad=0
    for m in (3,4,7,13):
        # g=1/(1-z/2), nonpolynomial. No common lower cut on modes.
        def phi(x):
            col={x+m:F(1)}
            for j in range(x+1):
                y,w=proj(x,0,j,2)
                add(col,y,w/2**j)
            return col
        for N in (-17,-4,-1,0,1,m-1,m,m+1,m+2,m+3,2*m):
            def f(x):
                col={}
                for j in range(max(0,x+N)+1):
                    y,w=proj(x,max(0,N),max(0,-N)+j,2)
                    add(col,y,w/2**j)
                return col
            def A(n,x):
                if n>N or x<1 or x+n<1: return F(0)
                return F(x+n,(x+max(0,N)+1)*2**(N-n))
            for x in (1,2,3,5,9,19):
                fc=f(x)
                assert set(fc)==set(range(1,x+N+1))
                assert set(phi(x))==set(range(1,x+1))|{x+m}
                left=apply(fc,phi)
                right=apply(phi(x),f)
                # Actual (T_phi T_f - T_f T_phi) coefficient, including missing entries.
                for y in range(1,max(4,x+N+m+3)):
                    q=y-x
                    rhs=wrong=F(0)
                    for j in range(N-q+1):
                        term=(F(x-j,x+1)*A(q+j,x-j)-F(y,y+j+1)*A(q+j,x))/2**j
                        rhs+=term
                        if j<x: wrong+=term
                    lhs=A(q-m,x)-A(q-m,x+m)
                    actual=left.get(y,0)-right.get(y,0)
                    assert actual==lhs-rhs
                    bad+=int(lhs-wrong!=actual)
                    count+=1
                # (2I - 3T_phi) always commutes, also at unit input.
                def affine(k):
                    z={i:-3*v for i,v in phi(k).items()}
                    add(z,k,2)
                    return z
                assert apply(affine(x),phi)==apply(phi(x),affine)
    assert bad>0
    print("Infinite-tail tests:",count,"matrix entries.",bad,"fail if both factors use j<x.")
    # Outside the conjecture, recover the published squares. For a mode
    # e^(is theta) r^p (log r)^q, the denominator is 2x+s+p.
    def mode(x,s,p,q=0):
        return F(2*(x+s)*(-1)**q,(2*x+s+p)**(1+q))
    for m,a in [(1,1),(2,1),(3,3),(4,4),(8,8)]:
        for x in range(1,40):
            if (m,a)==(2,1):
                cross=-mode(x,2,0)+2*mode(x,2,2)+mode(x,2,4)
            else:
                cross=mode(x,m,m)+mode(x,m,3*m)+2*m*mode(x,m,m,1)
            assert cross==F(x,x+a)+F(x+m,x+m+a)
            assert mode(x,0,2*a)+2*a*mode(x,0,2*a,1)==F(x,x+a)**2
            assert mode(x,2*m,2*m)==1
    # g=0 lets z commute with z^m although the shift 1 is outside {0,m}.
    for m in range(3,9):
        for x in range(1,10):
            z=lambda i: dict([proj(i,1,0)])
            power=lambda i: dict([proj(i,m,0)])
            assert apply(z(x),power)==apply(power(x),z)
            assert x+1 in z(x) and x+1 not in power(x) and x+1!=x
    # At x=1 the j=1 conjugate term vanishes. Dropping the conjugation
    # produces a positive shift. Forgetting the projection factor y
    # already breaks the identity operator in column 2.
    assert proj(1,0,1,2)==(0,0) and proj(1,1,0,2)==(2,F(2,3))
    assert proj(2,0,0)[1]==1 and F(1,2)!=proj(2,0,0)[1]
    print("Outside-domain controls passed for m=1,2, higher powers and g=0.")
    print("Conjugation and monomial-normalization controls passed.")

if __name__=="__main__":
    check_columns()
    rows=check_exception()
    if len(sys.argv)>1: check_grid(sys.argv[1],rows)
    print("All independent exact checks passed.")
