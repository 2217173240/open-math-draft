"""Rational certificates, independent of Lean. No floating-point tests."""
from fractions import Fraction as Q
from math import isqrt

def floor_fixed_sqrt(r, scale):
    """Return floor(scale*sqrt(r)) with an integer certificate."""
    low = isqrt(r.numerator * scale**2 // r.denominator)
    assert low**2 * r.denominator <= r.numerator * scale**2 < (low+1)**2 * r.denominator
    return low

def finite(digits, n):
    """Bracket the actual scaled root at d=1/2 by outward-rounded integer operations."""
    scale = 10**24
    unit = 10**digits
    # T = sum_{k>n} k^(-3/2) lies between 2/sqrt(n+1) and 2/sqrt(n).
    tlo = floor_fixed_sqrt(Q(4, n+1), scale)
    thi = floor_fixed_sqrt(Q(4, n), scale) + 1
    weights = [floor_fixed_sqrt(Q(1,k**3), scale) for k in range(1,n+1)]
    def sign(m):
        # Test a=1+m/(unit*n), i.e. n*theta=m/unit. Both arrays enclose
        # quantities after multiplication by scale; the product uses scale^2.
        den = unit*n
        num = den+m
        lo = hi = scale
        inc_lo = inc_hi = 0
        for w in weights:
            lo = (lo*num)//den
            hi = (hi*num+den-1)//den
            inc_lo += w*(lo-scale)
            inc_hi += (w+1)*(hi-scale)
        if inc_hi < tlo*scale:
            return -1
        if inc_lo > thi*scale:
            return 1
        return 0
    def last_below(threshold):
        a, b = 0, 2*unit
        assert sign(a) < threshold <= sign(b)
        while a+1 < b:
            mid = (a+b)//2
            if sign(mid) < threshold:
                a=mid
            else:
                b=mid
        return a
    a = last_below(0)
    b = last_below(1)+1
    assert sign(a)==-1 and sign(b)==1
    assert 7*unit < 10*a < 10*b and 20*b < 19*unit
    s_lo = sum(i*w for i,w in enumerate(weights,1))
    s_hi = s_lo + n*(n+1)//2
    rl = n*tlo*unit//s_hi
    rh = n*thi*unit//s_lo + 1
    assert b < rl
    return a,b,rl,rh

def kernel_bounds(d,u):
    # For j>=1 the ratio of consecutive terms is
    # u*(j-d)/((j+1)*(j+1-d)) < u/(j+1) whenever u>0.
    assert 0<d<1 and u>=0
    term=Q(1)
    total=Q(0)
    count=50
    for j in range(1,count+1):
        term *= u/j
        total += term/(j-d)
    r=u/(count+1)
    assert 0<=r<1
    return total,total+term/(count-d)*r/(1-r)

def implicit(d,digits):
    unit=10**digits
    c=(1-d)/d
    a,b=0,int(c*unit)+1
    while b-a>1:
        m=(a+b)//2
        low,high=kernel_bounds(d,Q(m,unit))
        if high<1/d:
            a=m
        elif low>1/d:
            b=m
        else:
            raise ArithmeticError("series bound too wide for bisection")
    assert 0<a<b<c*unit
    assert kernel_bounds(d,Q(a,unit))[1]<1/d<kernel_bounds(d,Q(b,unit))[0]
    return a,b

def fixed(m,digits):
    s=10**digits
    return f"{m//s}.{m%s:0{digits}d}"

if __name__=='__main__':
    print("Rational enclosures for d = 1/2, true infinite tail")
    for n in [64,256,1024,4096]:
        a,b,l,h=(fixed(v,6) for v in finite(6,n))
        print(f"n={n:4d}  {a} < n theta_n < {b}    {l} < n R_n < {h}")
    print("Rational enclosures for the implicit limit")
    for d in [Q(1,10),Q(1,4),Q(1,2),Q(3,4),Q(9,10)]:
        a,b=(fixed(v,12) for v in implicit(d,12))
        print(f"d={str(d):>4}  {a} < u < {b}    proposed = {(1-d)/d}")
