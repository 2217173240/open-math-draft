"""Independent referee tests. Python >=3.9, standard library, assertions enabled.
All inequalities in this file are rational, including root counts and lower
certificates. Rounded display of margins is the only floating point use.
"""
from fractions import Fraction as Q
from math import comb, factorial, ceil, gcd, lcm, sqrt
from collections import Counter
from functools import reduce
from itertools import zip_longest
assert __debug__
def p(xs):
    a=list(map(Q,xs))
    while a and a[-1]==0:a.pop()
    return tuple(a)
one=p([1]); x=p([0,1]); step=p([-1,1])
def add(a,b):return p(s+t for s,t in zip_longest(a,b,fillvalue=0))
def scale(a,c):return p(s*c for s in a)
def sub(a,b):return add(a,scale(b,-1))
def mul(a,b):
    v=[Q(0)]*(len(a)+len(b))
    for i,s in enumerate(a):
        for j,t in enumerate(b):v[i+j]+=s*t
    return p(v)
def pw(a,n):return reduce(mul,[a]*n,one)
def der(a):return p(i*s for i,s in enumerate(a) if i)
def val(a,t):return reduce(lambda y,c:y*t+c,reversed(a),Q(0))
def divrem(a,b):
    assert b
    q=[0]*max(0,len(a)-len(b)+1)
    while a and len(a)>=len(b):
        j=len(a)-len(b);q[j]=a[-1]/b[-1]
        a=sub(a,(Q(0),)*j+scale(b,q[j]))
    return p(q),a
def canon(a):
    if not a:return ()
    z=lcm(*(s.denominator for s in a))
    b=[int(s*z) for s in a];g=gcd(*b)
    return tuple(u//g for u in b)
def iso(a,lo,hi,eps):
    """Sturm isolation in (lo,hi), endpoints handled by the caller."""
    if not a or lo==hi:return []
    for t in [lo,hi]:
        while len(a)>1 and val(a,t)==0:
            a,rem=divrem(a,p([-t,1]));assert not rem
    if len(a)<2:return []
    def chain(h):
        ch=[h,der(h)]
        while ch[-1]:
            _,r=divrem(ch[-2],ch[-1]);ch.append(p(canon(scale(r,-1))))
        return ch[:-1]
    seq=chain(a)
    if len(seq[-1])>1:
        a,rem=divrem(a,seq[-1]);assert not rem
        seq=chain(a)
    ss=list(map(canon,seq))
    def changes(t):
        s=[];n=t.numerator;d=t.denominator
        for f in ss:
            v=f[-1];z=d
            for c in f[-2::-1]:v=v*n+z*c;z*=d
            if v:s.append(v>0)
        return sum(u!=v for u,v in zip(s,s[1:]))
    ans=[]
    def worker(l,r,i,j):
        assert i>=j
        if i==j:return
        if r-l<=eps and i==j+1:
            assert val(a,l)*val(a,r)<=0
            ans.append((l,r));return
        mid=(l+r)/2;t=changes(mid)
        worker(l,mid,i,t);worker(mid,r,t,j)
    worker(lo,hi,changes(lo),changes(hi))
    return ans
def casteljau(a):
    left=[];right=[]
    while a:
        left.append(a[0]);right.append(a[-1])
        a=[(v+w)/2 for v,w in zip(a,a[1:])]
    return left,right[::-1]
def cover(a,b,depth=0):
    """All points have a positive branch, via recursively bisected Bernstein hulls."""
    assert depth<150
    if min(a)>0 or min(b)>0:return 1
    assert max(a)>0 or max(b)>0
    l,r=casteljau(a);u,v=casteljau(b)
    return cover(l,u,depth+1)+cover(r,v,depth+1)
def bern(a,l,h):
    n=max(0,len(a)-1)
    # Convert by translating to the left endpoint, rescaling and degree elevation.
    c=[sum(a[j]*comb(j,i)*l**(j-i) for j in range(i,len(a)))*(h-l)**i for i in range(n+1)]
    return [sum(c[j]*Q(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
def bincoeff(N,k):return p(Q(comb(k,j),comb(N,j)) for j in range(k+1))
def disk(m,k):
    N=m+k;d=Q(m,k*(N-1));q=Q(k,N)
    u=[c/q**j for j,c in enumerate(bincoeff(N,k))]
    assert u[:2]==[1,1] and 1-(u[2] if k>1 else 0)==d and 0<d<=1
    a=[v-w for v,w in zip(u,u[1:]+[0])]
    assert sum(a)==1 and min(a)==0 and a[1]==d
    assert all(a[j]==j*m*u[j]/(k*(N-j)) for j in range(k+1))
    # z=1/(1+it). Expand at the antipodal point instead of using Abel estimates.
    v=[sum(u[j]*comb(k-j,i) for j in range(k+1)) for i in range(k+1)]
    e=p((-1)**(i//2)*v[i] for i in range(0,k+1,2))
    o=p((-1)**(i//2)*v[i] for i in range(1,k+1,2))
    sq=add(mul(e,e),mul(x,mul(o,o)))
    rhs=mul(p([2+2*d,1]),p(comb(k-1,j) for j in range(k)))
    gap=sub(sq,rhs)
    if k==1:assert not gap
    else:
        assert 0<len(gap)<=k-1 and gap[0]>0
        # u=t²=y/(1-y). Multiplying by (1-y)^deg gives Bernstein coefficients directly.
        a=[c/comb(len(gap)-1,j) for j,c in enumerate(gap)]
        stats['disk hulls']+=cover(a,[Q(0)])
    # Increasing the boundary coefficient by 10^-12 fails at a fixed rational t.
    T=Q(10**24)
    assert val(gap,T)<(1+T)**(k-1)/10**12
    assert (d==1)==(k==1)
    stats['disk pairs']+=1
def primitive(N,m):
    """From integration of v^m(1-v)^k, before invoking Lawless's quotient expansion."""
    k=N-m
    L=p(Q((N+1)*(-1)**(k-j)*comb(k,j),N+1-j) for j in range(k+1))
    assert val(L,1)==Q(1,comb(N,k))
    R,rem=divrem(sub(scale(pw(x,N+1),val(L,1)),L),pw(step,k+1))
    assert not rem and R==bincoeff(N,m)
    alt=()
    for j,c in enumerate(bincoeff(N,k)):alt=add(alt,scale(mul(pw(x,j),pw(step,k-j)),c))
    assert alt==L
    return L,R
def norm_samp(H,r,t):
    # Rational parametrization of the original circle and exact Gaussian Horner evaluation.
    u=r*(1-t*t)/(1+t*t); v=r*2*t/(1+t*t)
    a=b=Q(0)
    for c in reversed(H):a,b=a*u-b*v+c,b*u+a*v
    return u,a*a+b*b
def normpoly(H,r):
    # Interpolate the secant data, then compare with the paper's polynomial.
    a=();basis=one
    for i in range(len(H)):
        u,y=norm_samp(H,r,Q(i))
        a=add(a,scale(basis,(y-val(a,u))/val(basis,u)))
        basis=mul(basis,p([-u,1]))
    U=[one,x]
    while len(U)<len(H):U.append(sub(scale(mul(x,U[-1]),2),scale(U[-2],r*r)))
    b=()
    for i,s in enumerate(H):
        for j,t in enumerate(H):b=add(b,scale(U[abs(i-j)],s*t*r**(2*min(i,j))))
    assert a==b
    for t in [Q(-7,4),Q(1,1024),Q(579,2)]:
        u,y=norm_samp(H,r,t);assert val(a,u)==y
    return a
def radial(N,m,r,L,R):
    k=N-m
    A=normpoly(L,r);B=normpoly(R,r);D=p([1+r*r,-2]);Qk=pw(D,k)
    assert len(A)<=k+1 and len(B)<=m+1
    C=sub(mul(der(A),D),scale(mul(A,der(D)),k))
    assert mul(C,pw(D,k-1))==sub(mul(der(A),Qk),mul(A,der(Qk)))
    E=sub(A,mul(B,Qk))
    assert len(C)<=k and len(E)<=N+1 and len(der(B))<=m
    if r==1:
        assert val(A,1)==Q(1,comb(N,k)**2) and val(D,1)==0
        assert val(A,Q(1)-Q(1,10**20))>10**10*val(Qk,Q(1)-Q(1,10**20))
        stats['pole exclusions']+=1
    pts=[(-r,'left')]+([(r,'right')] if r!=1 else [])
    for g,tag in [(C,'X stationary'),(der(B),'Y stationary'),(E,'tie')]:
        for l,h in iso(g,-r,r,Q(1,2**62)):
            pts.append(((l+h)/2,tag));stats['isolated roots']+=1
    assert len(pts)<=2*N
    def value(t):
        assert val(Qk,t)>0
        return max(val(A,t)/val(Qk,t),val(B,t))
    ub,t,kind=min((value(t),t,tag) for t,tag in pts)
    lb=ub-Q(1,10**12)
    assert lb>1
    # A full-interval certificate, independent of occurrence or ordering of derivative roots.
    stats['radial hulls']+=cover(bern(sub(A,scale(Qk,lb)),-r,r),bern(sub(B,scale(one,lb)),-r,r))
    stats['split certificates']+=1;stats['opt '+kind]+=1
    if N==2 and r==1:assert t==-1 and ub==Q(25,16)
    return ub,m,t,kind
def constants():
    # k=1, rho²=N/(N+1). Rational branch is precisely constant on a nonempty circle.
    for N in range(2,20):
        a=Q(N+1,N);d=1/a
        A=p([1+a*a*d,-2*a]);D=p([1+d,-2])
        assert A==scale(D,a) and not sub(mul(der(A),D),mul(A,der(D)))
        if N==2:
            B=p([1+d/4,1])
            assert sub(B,scale(one,a))==p([Q(-1,3),1])
            assert Q(1,9)<d  # plateau from -rho through x=1/3
    # Tie identically and both derivatives zero. The two endpoints must survive.
    D=p([3,-2]);A=scale(D,3);B=p([3])
    assert not der(B) and not sub(A,mul(B,D)) and not sub(mul(der(A),D),mul(A,der(D)))
    assert val(D,-1)>0 and val(D,1)>0
    # Out-of-domain synthetic branches supply a flat tie and a strictly decreasing maximum.
    assert val(D,1)<val(D,-1) and not iso(der(D),Q(-1),Q(1),Q(1,100))
    # A repeated root plus zeros at both endpoints.
    h=mul(mul(pw(x,2),pw(step,2)),p([1,1]))
    assert len(iso(h,Q(-1),Q(1),Q(1,1000)))==1
    print('constant k=1 branch: N=2 at rho²=2/3, min²=3/2 on [-rho,1/3].')
def tables():
    expected={5:[Q(41,256),Q(41,256),Q(19,32)],6:[Q(31,128)]*2,7:[Q(139,512)]*2,8:[Q(871,2048)]*2}
    p0,p1=one,x
    for j in range(2,9):
        p0,p1=p1,mul(x,sub(scale(p1,2),p0))
        if j<5:continue
        f=sub(p([Q(1,2)]),p1[2:]);zz=[Q(0)]+([Q(3,16)] if j==5 else [])+[Q(3,8),Q(3,4)]
        actual=[min(y*comb(j-2,i) for i,y in enumerate(bern(f,a,b))) for a,b in zip(zz,zz[1:])]
        assert actual==expected[j]
        print('rational certificate',j,*actual)
    for l,h,c,b2,row in [(Q('.1'),Q('.25'),Q(2),Q(5),[86,118,136,93,69,8]),(Q('.25'),Q('.4'),Q('1.74'),Q('4.5'),[119,97,42,0,0,0]),(Q('.4'),Q('.5'),Q('1.55'),Q(4),[89,0,0,0,0,0])]:
        product=(1-c*h)*sum((3*h)**j/factorial(j) for j in range(7))
        assert product>=1 and b2<=6-9*h*h+4*h**4
        for j,entry in enumerate(row,1):
            b={1:Q('2.5'),2:b2}.get(j,Q(2,5)*(j+1)**2)
            f=p([0,0,c,-b]);points=[l,h]+[t for t in [2*c/(3*b)] if l<=t<=h]
            y=j*Q(5,4)**(j-1)*max([Q(0)]+[val(f,t) for t in points])
            assert ceil(1000*y)==entry,(j,l,y,entry)
        assert c-Q(sum(row),1000)>=Q('1.46')
        print('cap product',product,'deficits',*row,'residual',c-Q(sum(row),1000))
stats=Counter()
if __name__=='__main__':
    constants();tables()
    for k in [*range(1,21),25,31,40,60]:
        for m in sorted({1,2,3,4,9,21,100,10**6,k,k*k}):disk(m,k)
    print('boundary coefficient if (m,k)=(1,2):',1+2*Q(1,4),'reversed:',1+2*Q(2,2))
    # On z=(1+i*sqrt(3))/4, x=1/4. F=1+z+3*z²/4, with z²=z/2-1/4.
    a,b,t=Q(13,16),Q(11,8),Q(1,4)
    assert a*a+(2*a*b+b*b)*t-(1+3*t)==-Q(15,256)
    # For k=1, c=1 and c=-3 give the same boundary norm; -3 is not the largest c.
    assert [2*c+c*c for c in (1,-3)]==[3,3]
    assert all(2*c+c*c>3 for c in (Q('1.00001'),Q('-3.00001')))
    radii=list(map(Q,['.0001','0.02','0.25','0.75','0.8','.999','1','1.001','1.25','2','5','20','100']))
    for N in range(2,9):
        spl={m:primitive(N,m) for m in range(1,N)}
        for m,(L,R) in spl.items():
            assert val(L,0)==(-1)**(N-m) and val(R,0)==1
            stats['radius zero']+=1
        for r in radii:
            results=[radial(N,m,r,*spl[m]) for m in spl]
            ub,m,t,tag=min(results)
            # The minimum over ALL splits satisfies the same 10^-12 squared-value enclosure.
            if r==Q('.0001'):
                h=Q(N+1,2*N*N)
                assert (1+(h-Q('.001'))*r*r)**2<ub-Q(1,10**12) and ub<(1+(h+Q('.001'))*r*r)**2
            if N==2 and r==100:assert ub>81  # defeats the source grid program's initialization
            print('N',N,'rho',r,'best sample m',m,tag,'margin ~',format(sqrt(float(ub))-1,'.11g'))
    print(dict(stats))
    print('PASS. For every positive-radius split the tested candidate estimate brackets the continuous minimum from above to within 10^-12 in the squared objective.')
