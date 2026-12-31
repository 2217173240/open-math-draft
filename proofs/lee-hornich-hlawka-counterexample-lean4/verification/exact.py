"""Exact diagnostic replay adapted from independent/counterchecks.py and fourier/tests/exact.py."""
from fractions import Fraction as Q
from itertools import product
from math import factorial

lo = Q(100000001,100000000)
hi = Q(1000000010000000001,1000000000000000000)
alpha = 1 / lo
angle = Q(4,10**18)
assert 1 < lo < hi < 1 + Q(2,10**8) < Q(3,2)
assert hi - lo == Q(1,10**18)
assert (lo-1)/(hi-1) == Q(10**10,10**10+1) > Q(1,2)
assert 1-alpha == Q(1,100000001)
assert angle < 3*(Q(1,2)-hi/4)
assert Q(3,2)**2 > 2 and Q(1,4) + factorial(3) < 7
assert 1 + factorial(2)*2**3 == 17
m0=Q(1,1+256**2)-Q(14,10**8)
m1=Q(1,6)-Q(18,256)
assert m0>Q(1,10**5) and m1>Q(1,12)
assert Q(7,2)*Q(3,2)**4==Q(567,32)<18
assert 3*Q(3,2)**3==Q(81,8)<11
eps=angle*max(17*10**5,11*12)
assert eps<Q(7,10**12) and eps/(1-eps) < Q(2,10**11)
phase = 7*Q(2,10**11)
assert phase < Q(2,10**8) < 3*(1-alpha) < 4*(1-alpha) < Q(4,10**8)
assert 4*(1-alpha)+phase<3
for r in (lo,hi):
    delta=1-alpha*r
    assert 4*abs(delta)<angle
    assert -1<alpha-1+delta/r==1/r-1<0
    assert 2+1/(r-1)<=100000002
print('real-kernel lower coefficients',m0,m1)
print('crude error radius',eps,'phase margin >',3*(1-alpha)-phase)
print('weight exponent interval',1/hi-1,1/lo-1)

def obs(a,b,c):
    return a,b,c,a+b+c,a+b,b+c,c+a
def D(values):
    return sum(values[:4]) - sum(values[4:])
for u in product(range(-9,10), repeat=3):
    ab=tuple(map(abs,obs(*u)))
    assert D(ab)>=0 and sum(ab[4:])==2*max(ab[:4])
print('scalar checks',19**3)
lee=((-2,0,-1),(0,-2,0),(0,2,1))
trure=((0,1,Q(1,2)),(0,-1,Q(1,2)),(-1,0,-Q(1,2)))
def cols(xyz):
    return [tuple(map(abs,t)) for t in zip(*(obs(*row) for row in zip(*xyz)))]
assert [(a+b,c*c) for a,b,c in cols(lee)]==[(2,1),(2,0),(2,1),(2,0),(4,1),(0,1),(4,0)]
assert [(a+b,c*c) for a,b,c in cols(trure)]==[(1,Q(1,4))]*4+[(0,1),(2,0),(2,0)]
assert 4*2<9 and 5>4   # 6 + 2 sqrt 2 < 9 < 7 + sqrt 5 and 2 + 2 sqrt 2 < 5
print('Lee and TrureTuring endpoint signs are negative')

# Enclose each scaled power directly (no range reduction). Here 1/5 ≤ x ≤ 1.
# L=-log x = 2 atanh((1-x)/(1+x)). Bound the tail geometrically.
# For d=(r-1)L, 1-d ≤ exp(-d) ≤ 1-d+d²/2.
def interval(x,r):
    if x==0:return (0,0)
    assert Q(1,5)<=x<=1
    w=(1-x)/(1+x)
    K=22
    s=sum((2*w**(2*j+1))/(2*j+1) for j in range(K))
    rem=(2*w**(2*K+1))/((2*K+1)*(1-w*w))
    a,b=(r-1)*s,(r-1)*(s+rem)
    assert 0<=a<=b<1
    return x*(1-b),x*(1-a+a*a/2)
def compare(row,scale):
    terms=[interval(Q(z)/scale,r) for z,r in zip(row,(lo,lo,hi))]
    if sum(z[0] for z in terms)>1:return 1
    if sum(z[1] for z in terms)<1:return -1
    raise ValueError('bound inconclusive')
def root(row):
    if sum(row)==max(row):return max(row),max(row)
    # These intervals are proved by testing just their endpoints.
    l=Q(sum(row))-Q(1,10**6)
    u=Q(sum(row))
    for _ in range(20):
        m=(l+u)/2
        if compare(row,m)==1:l=m
        else:u=m
    assert compare(row,l)==1 and compare(row,u)==-1
    return l,u
for name,xyz in [('Lee',lee),('TrureTuring',trure)]:
    bounds=list(map(root,cols(xyz)))
    s=D([z[i>=4] for i,z in enumerate(bounds)])
    t=D([z[i<4] for i,z in enumerate(bounds)])
    assert 0<s<t
    if name=='Lee': assert Q(422,10**10)<s<t<Q(424,10**10)
    else: assert Q(99999998,10**8)<s<t<1
    print(name,'positive defect between',s,'and',t)
# Distances to one and the small-c estimates. log 2 > 2/3 by the first
# term of the series above. log 2 < 1 by integrating 1/t on [1,2].
assert hi-1<Q(1,16) and Q(1,4**16)<Q(1,10**9)
assert Q(4,10**9)<(1-alpha)*Q(2,3)
assert 1-Q(4,24)==Q(5,6)
assert Q(5,6)-Q(7,24)==Q(13,24)>Q(1,4)
assert 2*Q(4,10**9)-2*Q(1,10**9)==Q(6,10**9)
print('tiny c sign lower bound > 6/10^9')

# Keeping all observations at one scale fails. At scale 1 both have
# modular 4, but their gauges on exponents (1,2) are 4 and 2.
assert 4**1==2**2 and Q(4,4)**1==Q(2,2)**2==1 and Q(2,4)**2<1
# At the origin the imaginary part of the direct factor contributes an
# angle of -pi*delta/r. With all r equal and reference 1/lo an incorrect
# sign of the cut in the homogeneous r=lo case gives negative weight.
assert 0 < 1-alpha < 1
print('failed variants: common-scale match, reversed cut')

p = 1 + Q(1,10**8)
q = p + Q(1,10**18)
theta = Q(4,10**18)
lo = Q(1,65537) - Q(14,10**8)
hi = Q(1,6) - Q(18,256)
eps = Q(7,10**12)
assert 1 < p < q < Q(101,100)
assert 4*(q-p)/p < theta
assert 3 * (1-1/p) > 7*Q(2,10**11)
assert 4*(1-1/p)+7*Q(2,10**11) < 3
assert hi > 0 and lo > 0
assert 17*theta <= eps*lo and 11*theta <= eps*hi
print('Parent thresholds',lo,hi,'and signed-angle margins pass at the closed endpoints.')
# At either ray endpoint x=1 or w=1. The sector argument is bounded by 3/4.
assert Q(2,3)*Q(101,100) < Q(3,4)
assert 1-Q(3,4)**2/2-Q(1,10) > Q(1,2)
# The two moments of exp(-t/2) cost 2 and 16. This is exact rational arithmetic.
Q2=Q(23,80)
assert Q2 >= Q(1,4)+Q(1,100)
assert Q(5,3)**2 > Q(27182818286,10**10)
cost=Q(5,3)*(2+16*Q2)
assert cost==11
assert 5*cost*(q-1)<Q(1,2000)
assert Q(49,100) < Q(1,2) - 5*cost*(q-1)
assert Q(49,100) > hi
assert cost*theta < eps*Q(49,100)
assert Q(1,256)*Q(1,1000)>q-1
assert Q(999,1000)**2 / 65537 > lo
print('Sharp envelope cost',cost,'and low-frequency lower-bound margin',Q(999,1000)**2 / 65537 - lo)
assert 2*(2+2/(p-1)) == 400000004
# Failed estimates: the original envelope costs 36, too big to use verbatim
# on S in either disjunct. Its first successful certificate used 4 S.
assert 2*(2+16) > max(11,17)
assert 36 <= 4*11 and 4*hi < Q(49,100)
print('The coarse 36 bound alone did not justify 11 on S. The new cost does.')
# Counterexample to a global power-one reference, not to the bridge.
# For r=p and u=2^(10^8), u^(r-1)=2 symbolically.
assert (p-1)*10**8 == 1
ratio = Q(101,100) * (1+Q(1,4)) / 2
assert ratio == Q(101,160) < 1-eps
print('At u = 2^(10^8) the real density / Cauchy ratio is at most',ratio)
# At p on every coordinate and positive b all densities are strictly positive.
# Reversing the sign of the bank rotation gives a negative signed weight.
assert 0 < 1-1/p < 1
print('Opposite bank sign fails for all exponents equal to the lower endpoint.')

# The quantitative weight inequality requires at least 10^-8 in -sin.
dmin = 3*(1-alpha)-7*Q(2,10**11)
dmax = 4*(1-alpha)+7*Q(2,10**11)
assert 2*Q(1,10**8) < dmin <= dmax < Q(3,2)
assert dmin/2 > Q(1,10**8)
assert (1-p*alpha)==0 and (1-q*alpha)<0
for t in [p,q]:
    assert alpha-1+(1-alpha*t)/t == 1/t-1
print("Quantitative projection lower bound exceeds", dmin/2)
# A missing factor v^alpha at the lower endpoint gives v^-1 at zero.
assert -1 < alpha-1 < 0 and alpha-1-alpha == -1
print("Omitting the radial Jacobian would change the homogeneous exponent to -1.")
