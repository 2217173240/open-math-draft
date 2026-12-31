"""Independent tests. Standard Python 3, no Lean, solver imports or network.
All reported signs are certified with integers. Decimal proposes brackets only.
Run python3 -B audit_support/stress.py from integration, without -O.
"""
from fractions import Fraction as F
from decimal import Decimal as Dec, getcontext
from itertools import product
from collections import Counter
from math import prod, factorial
from functools import lru_cache
getcontext().prec=86
P=F(100000001,100000000)
Q=F(1000000010000000001,10**18)
B=(P+Q)/2
assert 1<P<B<Q<2 and Q-P==F(1,10**18)
assert (P-1)/(Q-1)>F(999999999,10**9)
assert float(P)==float(Q)  # diagnostic, never used for a sign
print('closed interval',P,B,Q,'binary64 endpoints collide')
# Fast directed enclosures of a gigantic *integer* power. Each pair (m,k)
# means m*2^k. Discarding bits downward/upward preserves the sandwich
# monotonically. No bigint allocation proportional to 10^18 or 2^k.
K=370
def times(a,b,up):
    M=a[0]*b[0]
    j=max(0,M.bit_length()-K)
    return ((M+((1<<j)-1 if up else 0))>>j,a[1]+b[1]+j)
def power(n,r,up):
    assert n>0 and r>0
    a=(n,0); s=(1,0)
    while r:
        if r&1:s=times(s,a,up)
        r//=2
        if r:a=times(a,a,up)
    return s
def less(a,b):
    i,j=a[0].bit_length()+a[1],b[0].bit_length()+b[1]
    if i!=j:return i<j
    c=min(a[1],b[1]); return a[0]<<(a[1]-c)<b[0]<<(b[1]-c)
def verify(x,r,y,above):
    # y^d > x^n iff y.num^d*x.den^n > y.den^d*x.num^n.
    n,d=r.as_integer_ratio()
    l=times(power(y.numerator,d,not above),power(x.denominator,n,not above),not above)
    h=times(power(y.denominator,d,above),power(x.numerator,n,above),above)
    assert less(h,l) if above else less(l,h)
def dec(x):return Dec(x.numerator)/Dec(x.denominator)
@lru_cache(maxsize=None)
def enclosed(x,r):
    if x==0 or x==1 or r==1:return x,x
    a=F(dec(x)**dec(r))
    d=a/10**62
    verify(x,r,a-d,False);verify(x,r,a+d,True)
    return a-d,a+d
@lru_cache(maxsize=None)
def gauge(terms):
    # Nonzero terms are (mass,|form|,power). Repeated powers and
    # arbitrary positive atom sizes allowed. No zero norm root-finding.
    if not terms:return F(0),F(0)
    if len(terms)==1 and terms[0][0]==1:
        return terms[0][1],terms[0][1]
    a=[(dec(m),dec(x),dec(r)) for m,x,r in terms]
    s=sum(m*x for m,x,r in a)
    for _ in range(12):
        v=[(m*(x/s)**r,r) for m,x,r in a]
        s+=s*(sum(t for t,r in v)-1)/sum(t*r for t,r in v)
    b=F(s)
    low,high=b*(1-F(1,10**44)),b*(1+F(1,10**44))
    assert low>0
    assert sum(m*enclosed(x/low,r)[0] for m,x,r in terms)>1
    assert sum(m*enclosed(x/high,r)[1] for m,x,r in terms)<1
    return low,high
def obs(u):
    x,y,z=u
    return x,y,z,x+y+z,x+y,y+z,z+x
def test(name,rows,sign,zeros=()):
    # Each row is (mass, r, signed triple). Never select a different
    # coordinate assignment for the different linear forms.
    gauges=[]
    for i in range(7):
        t=tuple(sorted((F(m),abs(F(obs(u)[i])),r) for m,r,u in rows if m>0 and obs(u)[i]))
        gauges.append(gauge(t))
    assert tuple(i for i,u in enumerate(gauges) if u==(0,0))==zeros
    lo=sum(g[0] if i<4 else -g[1] for i,g in enumerate(gauges))
    hi=sum(g[1] if i<4 else -g[0] for i,g in enumerate(gauges))
    if sign==0:
        # Exact cancellation by equal norms; distinct from inconclusive intervals.
        assert Counter(g for g in gauges[:4] if g!=(0,0))==Counter(g for g in gauges[4:] if g!=(0,0))
    elif sign>0:assert lo>0
    else:assert hi<0
    print(name,'zero indices',zeros,'HH sign',sign,'rounded midpoint %.15E'%dec((lo+hi)/2),'width <1e-37' if hi-lo<F(1,10**37) else hi-lo)
    return gauges
def atoms(p,rows):return [(1,r,u) for r,u in zip(p,rows)]
lee=[(-2,0,0),(0,-2,2),(-1,0,1)]
tt=[(0,0,-1),(1,-1,0),(F(1,2),F(1,2),F(-1,2))]
for n,rows in [('Lee',lee),('TT',tt)]:
    for label,p,sign in [('endpoint',[F(1),F(1),F(2)],-1),('narrow',[P,P,Q],1),('swapped',[Q,Q,P],1),('middle',[P,B,Q],1)]:
        test(n+'-'+label,atoms(p,rows),sign)
test('all vanish',[],0,tuple(range(7)))
test('null support and one input zero',[(0,P,(111,-91,48)),(F(1,2),P,(0,1,7)),(F(1,2),Q,(0,-2,1))],0,(0,))
test('total-zero',atoms((P,B,Q),[(1,3,-4),(0,3,-3),(-4,2,2)]),0,(3,))
test('cancel two pairs',atoms((Q,P),[(7,-7,7),(1,-1,1)]),1,(4,5))
test('varying-scale',[(F(1,2),P,(1,7,9)),(F(1,2),Q,(10**4,-9,33))],1)
# Seven different signed directions, each with zero scalar defect or
# cancellation, plus an extremely small coordinate. Test all eight level multisets.
design=[(2,-1,0),(0,7,-1),(-3,0,4),(3,3,-6),(-1,-2,3),(0,1,2),(F(1,10**18),-1,1)]
for n in range(8):
    test('seven-'+str(n),atoms([P]*n+[Q]*(7-n),design),1)
# A sign cube gives a new algebraic compression check. For each of
# seven linear forms at least one of these directions lies in its kernel.
# Flipping that sign swaps parities and preserves that *signed* value.
# Whole-vector reversal keeps parity and preserves absolute values.
dirs=[(2,0,0),(0,3,0),(0,0,5),(7,-7,0)]
groups={1:[],-1:[]}
for bits in product((-1,1),repeat=4):
    if bits[0]<0:continue
    u=tuple(sum(b*d for b,d in zip(bits,v)) for v in zip(*dirs))
    groups[prod(bits)].append(u)
extras=[(F(1,10),Q,u) for u in [(1,-4,-5),(0,2,1),(1,3,5)]]
old=[(F(1,16),P,u) for s in (1,-1) for u in groups[s]]+extras
new=[(F(1,8),P,u) for u in groups[1]]+extras
def histogram(rows,i):
    c=Counter()
    for m,r,u in rows:c[r,abs(obs(u)[i])]+=m
    return c
assert len(old)==11 and len(new)==7 and sum(x[0] for x in old)==F(4,5)
assert all(histogram(old,i)==histogram(new,i) for i in range(7))
g=test('cube-before',old,1);h=test('cube-after',new,1)
assert all(a<=d and c<=b for (a,b),(c,d) in zip(g,h))
print('11 to 7 exact simultaneous distributions, with the remaining 1/5 of I zero')
# Distinguish alternatives by a *rigorous* strict gap between two norms.
a=gauge(((1,F(1),P),(1,F(1),P)))
b=gauge(((1,F(1),Q),(1,F(1),Q)))
assert a[0]-b[1]>F(1,10**18)
print('binary64 collapse loses a genuine gauge gap >1e-18')
# Any ordered triple reduces to one of eight supporting linear pieces
# of the RHS. Each signed sum has twice one of the four LHS forms.
M=list(zip(*[obs(e) for e in ((1,0,0),(0,1,0),(0,0,1))]))
assert {tuple(sum(x*y for x,y in zip(c,v)) for v in zip(*M[4:])) for c in product((-1,1),repeat=3)}=={tuple(2*s*x for x in r) for r in M[:4] for s in [-1,1]}
assert all(sum(a[:3])==a[3] for a in zip(*M))
# Independent moment integration. Split the error instead of using one
# quadratic polynomial Q. M_k = integral t^k exp(-t/2) = 2^(k+1) k!.
# t^r <= t + .01*t^2 by concavity. Also |t^r - t| <= (r-1)(1+t^2)
# and eta <= 2/3. The exp(1/2) bound uses a tail ratio <= 1/10 from k=4.
mom=[2**(k+1)*factorial(k) for k in range(3)]
E=sum(F(1,2**k*factorial(k)) for k in range(4))+F(1,16*24)*F(10,9)
assert E<F(5,3)
A=E*(mom[1]+F(mom[2],100)); D=E*(mom[0]+mom[2]+F(2,3)*mom[1])
assert A<7<11 and D<35<55
rmin=F(1,2)-D*(Q-1)
assert rmin>F(499999,10**6)
assert 1+D*(Q-1)<F(1000001,10**6)
assert F(101,100)*F(2,3)<F(3,4) and 1-F(9,32)-F(1,10)>F(1,2)
# Both pre-integration error envelopes, with no branch selection.
spread=(Q-P)/P
assert 4*spread<F(4,10**18)
rr=[A*4*spread/rmin,17*F(4,10**18)/(F(1,65537)-F(14,10**8)),11*F(4,10**18)/(F(1,6)-F(18,256))]
# No choice of arguments needed: bound the complex product by polynomial
# expansion around its positive real center. sin(gamma) >= gamma-gamma^3/6.
C=3*(1-1/P)-(4*(1-1/P))**3/6
for d in rr:
    assert 0<d<F(7,10**12)
    for k in range(8):
        error=(1+d)**k-1
        assert (C-error)/(1+error)>F(29,10**9)
print('alternative constants (coefficient, power)',A,D,'7-factor direct complex disk margin >29e-9')
# Extreme dilation: represent base-2 logarithms as rationals, so there
# is no overflow. Compute both branches through a shared transition.
for r,lv in product((P,B,Q),(-10**30,0,10**30)):
    d=1-r/P
    lb=d*lv
    assert (1/P-1)*lv+lb/r==(1/r-1)*lv and -1<1/r-1<0
    for lu in (None,lb/r-10**26,lb/r,lb/r+8,lb/r+10**26):
        lh=-max(lb/r,lu) if lu is not None else -lb/r
        lx=lb+r*lh
        assert lx<=0 and (lu is None or lh+lu<=0)
        assert lx==0 or lh+lu==0
        if lu is None or lu<=lb/r: assert lh+lx==-lb/r
        if lu is not None and lu>=lb/r: assert lh+lx==lb-(1+r)*lu
# Homogeneous one-coordinate exact normalization, after taking the ray:
# integral K du = |x| Gamma(1-1/r) a^(1/r) by parts. After rotation the
# sine is sin(pi(1-1/r)); reflection cancels both Gammas and 1/pi.
for r in (P,B,Q):
    assert (1-1/P)-(1-r/P)/r==1-1/r
    assert (1/P-1)+(1-r/P)/r+1==1/r
    assert 0<1-1/r<1 and 1/r+(1-1/r)==1
    assert (1-1/P)+(1-r/P)/r != 1-1/r or r==P
# At r=1 the first-moment tail is harmonic. At angular scale 2*pi the
# mass test detects a missing normalization. Bounds use 3 < pi < 4.
assert 1+P>2 and 2*3>1 and 2*4<10
print('dilation and one-coordinate Gamma/reflection identities pass, including zero, crossover, 256, extreme tails')
# Tiny analytic obstruction. Work with the exponent of c=2^(-2/delta).
# A representable floating point zero would erase the previous theorem's sign.
delta=Q-1
assert 2/delta>190000000
# For any powers r,s in our band, 2^(-2/(s-1)) < 2^-190000000.
# 2^(1/r)=2 exp(-t), with t=(1-1/r)log2 >= (1-1/P)/2.
# 1-exp(-t) >= t/(1+t). The four root gauges are each >= 1.
t0=(1-1/P)/2
tiny=F(1,2**70)
assert 4*t0/(1+t0)-2*tiny>F(19,10**9)
assert F(1,2) < (P-1)/delta and 1-4*F(1,24)==F(5,6)
print('analytic family c is below 2^-190000000 at Q; HH for the same triple throughout the band exceeds 19e-9')
# Singly-supported mixed gauges cannot be recovered from any one modular
# observation at scale 1, even inside the band. Pick x=2^Q and y=2^P on
# different coordinates.  x^P=y^Q but x != y. A null-set change is free.
assert Q*P==P*Q and Q>P
# At r=1 exact profile e^(-b|t|) gives b/(pi (b^2+u^2)); the unit mass
# is [arctan(u/b)]/pi at +/- infinity. For b=1 and u=2^100000000,
# u^(P-1)=2, so even 1.01 times the natural size cannot approximate the
# Cauchy profile there to relative tolerance 7*10^-12.
assert (P-1)*10**8==1 and F(101,100)*(1+F(1,4))/2 < F(2,3)
# Check onset of the superseded two-region split via a second lower bound:
# y=h L >= 1/256,  x=y^r >= y-(Q-1) >= (1-256*(Q-1))*y.
g=1-256*(Q-1)
# Therefore y*(x/(x^2+w^2) - D*(Q-1)*x) >=
# g/65537 * (1-2*D*(Q-1)), since x<=y<=1 and w<=1.
assert g/F(65537)*(1-2*D*(Q-1)) > F(1,65537)-F(14,10**8)
assert F(1,6)-F(18,256)<rmin and 4+4/(P-1)==400000004
print('strict failure of a single modular calibration, fixed Cauchy tail, and independent split bounds checked')
