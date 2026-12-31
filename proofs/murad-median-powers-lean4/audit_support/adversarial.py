"""Independent exact C71 checks. Python 3.9+, standard library only. No solver imports.
Construct a symmetric non-diagonal conic *from* a scalene triangle and a centre.
Check geometric contacts with its inverse matrix, distinct-set semantics, physical
medians, and the non-real reflection. Also test singular fibres and simple poles,
powers via rigorous dyadic intervals, and derivatives by companion matrix traces.
"""
from fractions import Fraction as R
from itertools import combinations, permutations
from collections import Counter
from math import isqrt, prod

# Gaussian rationals. The operators accept ordinary integers or fractions.
class Z:
    def __init__(self,x=0,y=0): self.x,self.y=R(x),R(y)
    def __repr__(self):return f'({self.x},{self.y})'
    def __hash__(self):return hash(self.x) if not self.y else hash((self.x,self.y))
    def __eq__(self,v):v=C(v);return (self.x,self.y)==(v.x,v.y)
    def __neg__(self):return Z(-self.x,-self.y)
    def __add__(self,v):v=C(v);return Z(self.x+v.x,self.y+v.y)
    __radd__=__add__
    def __sub__(self,v):return self+(-C(v))
    def __rsub__(self,v):return C(v)+(-self)
    def __mul__(self,v):v=C(v);return Z(self.x*v.x-self.y*v.y,self.x*v.y+self.y*v.x)
    __rmul__=__mul__
    def __truediv__(self,v):
        w=self*C(v).bar()
        return Z(w.x/C(v).sq(),w.y/C(v).sq())
    def __rtruediv__(self,v):return C(v)/self
    def __pow__(self,k):
        assert k>=0
        z=Z(1)
        for _ in range(k):z*=self
        return z
    def sq(self):return self.x**2+self.y**2
    def bar(self):return Z(self.x,-self.y)
def C(z):return z if isinstance(z,Z) else Z(z)
I=Z(0,1)
def dot(z,w):return (z*w.bar()).x
def unit(t):return (1+t*I)/(1-t*I)
def cyclic(t):
    for j in range(3):yield t[j],t[(j+1)%3],t[(j+2)%3]
def det(m):
    a,b,c=m
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))

def build(t,m):
    # Q is the inverse of the centred primal 2x2 matrix. For each sideline
    # n.x=h solve for Q by three independent linear equations; no focal formula.
    rows=[]
    for _,u,v in cyclic(t):
        n=I*(v-u)
        rows.append([n.x*n.x,2*n.x*n.y,n.y*n.y,dot(n,u-m)**2])
    d=det(rows)
    assert d
    return tuple(det([[r[3] if j==k else r[j] for j in range(3)] for r in rows])/d for k in range(3))
def checked(t,m,Q):
    A,F,B=Q
    D=A*B-F*F
    assert D and (D<0 or A>0)
    ext=asym=0
    for _,u,v in cyclic(t):
        n=I*(v-u); h=dot(n,u-m)
        qn=Z(A*n.x+F*n.y,F*n.x+B*n.y)
        assert dot(n,qn)==h*h
        if not h:
            assert D<0 and qn!=0
            # A line through the centre does not meet the finite tangent equation.
            asym+=1
            continue
        r=qn/h
        grad=Z(B*r.x-F*r.y,A*r.y-F*r.x)/D
        assert dot(r,grad)==dot(u-m,grad)==dot(v-m,grad)==1
        j=(m+r-u)/(v-u)
        assert j.y==0
        ext+=j.x<0 or j.x>1
    return ext,asym

def invariants(s,q,l):
    H=s+q.bar()*l
    return 9-H.sq(),27-18*H.sq()-H.sq()**2+8*(H**3/l).x
def average(s,q,S):
    X=(9-s.sq()-q.sq())-S
    a=q.bar()**3/(s*q).bar()**2
    b=3*s*q.bar()**2/(s*q).bar()+s**3/(s*q)
    return 27-18*(9-S)-(9-S)**2+4*(a.x*(X*X-2*(s*q).sq())+b.x*X+6*(s*s*q.bar()).x)
def pencil(s,q,z):
    n=z*z-s*z+q
    d=1-s.bar()*z+q.bar()*z*z
    assert n!=0 and d==z*z*n.bar() and d!=0
    b=n/d
    a=s+q.bar()*z*b-z
    f=(2*z-a)*(2/z-a/b)
    k=R(3,2)*(z/b-1/z)
    g=9+(z+a)*(1/z+a/b)-R(3,2)*a*(1/z+a/b+(z+a)/b)
    return a,b,f,g,k

def geometry():
    pts=[unit(R(i,4)) for i in [-9,-4,-2,0,1,3,6]]+[Z(-1)]
    O=Z(R(-49,3),R(13,9)); d=unit(R(4,7)); radius=R(31,13)
    stat=Counter()
    for t in combinations(pts,3):
        keys={frozenset(v) for v in permutations(t)}
        assert len(keys)==1 and len({prod(x) for x in permutations(t)})==1
        physical=[O+radius*d*z for z in t]
        Y=[(2*z-u-v).sq() for z,u,v in cyclic(t)]
        med2=[(z-(u+v)/2).sq() for z,u,v in cyclic(physical)]
        assert [m*4/radius**2 for m in med2]==Y
        assert sum(med2)==R(3,4)*sum((u-v).sq() for _,u,v in cyclic(physical))
        assert sum(m*m for m in med2)==R(9,16)*sum((u-v).sq()**2 for _,u,v in cyclic(physical))
        for m in [Z(),Z(R(3,11),R(-4,7)),Z(R(2,9),R(1,5)),Z(1,2),sum(t)/2]:
            Q=build(t,m)
            A,F,B=Q; D=A*B-F*F
            if D==0:stat['singular-excluded']+=1;continue
            ext,bad=checked(t,m,Q)
            if bad:stat['asymptotic-excluded']+=1;continue
            stat['ellipse' if D>0 else 'hyperbola']+=1
            stat['extension']+=bool(ext)
            stat['off-diagonal']+=F!=0
            # Rotating back from principal axes gives q=m^2-(Q11-Q22+2i Q12).
            s=2*m; q=m*m-Z(A-B,2*F); l=prod(t)
            assert sum(t)==s+q.bar()*l
            assert 1+q.sq()-s.sq()+2*m.sq()-2*(A+B)==0
            for j,(z,u,v) in enumerate(cyclic(t)):
                a,b,f,g,k=pencil(s,q,z)
                assert (a,b,f,g+k*(u-v),g-k*(u-v))==(u+v,u*v,Y[j],Y[(j+1)%3],Y[(j+2)%3])
            S,U=invariants(s,q,l)
            assert S==sum((u-v).sq() for _,u,v in cyclic(t))
            assert U==prod((u-v).sq() for _,u,v in cyclic(t)) and 0<3*U<=S*S
            if s*q!=0:
                r=((s*q).bar()*l).bar()/(s*q).bar()
                Sr,Ur=invariants(s,q,r)
                assert r.sq()==1 and Sr==S and average(s,q,S)==(U+Ur)/2
                stat['reflection changes U']+=Ur!=U
                stat['reflection U<0']+=Ur<0
                if U!=Ur:
                    assert (tracepow(S,U,1,7)-tracepow(S,Ur,1,7))*(U-Ur)<0
    # One sideline through the centre satisfies the dual quadratic but is an asymptote.
    t=(Z(R(3,5),R(4,5)),Z(-R(3,5),R(4,5)),Z(1))
    m=sum(t)/2
    assert checked(t,m,build(t,m))[1]==1
    # A nonconcentric *circle* from a 3:4:5 right triangle (unit circumradius).
    t=(Z(1),Z(-1),Z(R(7,25),R(24,25)))
    m=Z(R(1,5),R(2,5))
    Q=build(t,m)
    assert Q==(R(4,25),0,R(4,25)) and checked(t,m,Q)==(0,0)
    assert all(stat[k] for k in ['ellipse','hyperbola','off-diagonal','extension','reflection changes U','reflection U<0'])
    print('Direct inverse-matrix reconstruction',dict(stat))
    print('Separate right-triangle incircle and rejected asymptote passed.')

def tracepow(s,u,h,n):
    # Multiplication by X on R[X]/(cubic), in the basis 1,X,X^2.
    b=9*(s*s+u); c=4*s**3+36*u*(s-6*h)
    T=[[1,0,0],[0,1,0],[0,0,1]]
    for _ in range(n):
        T=[[c*z,x-b*z,y+6*s*z] for x,y,z in T]
    return sum(T[j][j] for j in range(3))
def traces():
    # d tr(C^n) = n tr(C^(n-1) C'), evaluated at S=1, U=0.
    # The last row of C^(n-1) is the coefficient of X^2 in X^(n-1+j)
    # modulo (X-4)(X-1)^2. Hermite interpolation gives (4^k-1-3k)/9.
    for n in range(1,101):
        d=lambda k:R(4**k-1-3*k,9)
        for h in [R(-7,3),R(0),R(31,11)]:
            m=n*(36*(1-6*h)*d(n-1)-9*d(n))
            assert m==-n*(9*(n-1)+(6*4**n-72*n+48)*h)
        for c in [R(-1),R(0),R(2,3)]:
            assert tracepow(R(1),c,0,n)>0
    for t in [R(0),R(1),R(3)-R(1,2**24)]:
        S=9-t*t
        cap=(3-t)**3*(1+t)
        for n in [2,3,6,11,32,47]:
            v=[tracepow(S,cap-u,1,n) for u in [R(0),R(1,2**45),R(1),R(100)]]
            assert all(x<y for x,y in zip(v,v[1:]))
    print('Hermite trace derivative and boundary leading trace n=1..100, strict matrix comparisons through n=47 passed.')

def poly_mul(a,b):
    c=[Z()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def sub(a,b):return [x-y for x,y in zip(a,b)]
def order(f,p):
    # Synthetic division about p, counting exact zeros and the first nonzero coefficient.
    for n in range(len(f)):
        r=f[-1]; q=[]
        for c in f[-2::-1]:q.append(r);r=r*p+c
        if r!=0:return n,r
        f=list(reversed(q))
    raise ValueError('zero polynomial')
def poles():
    # Clear F without rational-function cancellation, then measure both orders.
    for s,q,p,res in [(Z(1,2),Z(2,-3),Z(),Z(-2,-4)),(Z(2,1),Z(),Z(),Z(-6,-3)),
                      (Z(),Z(-R(9,4)),Z(R(3,2)),Z(R(9,4)*(1-R(81,16))))]:
        N=[q,-s,Z(1)];D=[Z(1),-s.bar(),q.bar()]
        top=poly_mul(sub(poly_mul([-s,Z(3)],D),poly_mul([Z(),q.bar()],N)),
                     sub(poly_mul([Z(3),-s.bar()],N),poly_mul([q,Z()],D)))
        bot=[Z()]+poly_mul(N,D)
        a,u=order(top,p);b,v=order(bot,p)
        assert b-a==1 and u/v==res
        print('Simple pole s,q,p',s,q,p,'orders',a,b,'residue',u/v)

# Closed enclosures of nonnegative numbers, scaled by W, computed only with integers.
W=2**230
def ceildiv(a,b):return -((-a)//b)
def bounds(x):
    return ((x.numerator*W)//x.denominator,ceildiv(x.numerator*W,x.denominator))
def sqrtb(x):
    a,b=x
    assert 0<=a<=b
    t=isqrt(b*W)
    return isqrt(a*W),t+(t*t!=b*W)
def mulb(x,y):return x[0]*y[0]//W,ceildiv(x[1]*y[1],W)
def power(x,n,k):
    # n/2^k is nonnegative, all operations round outwards.
    y=(W,W)
    for _ in range(k):x=sqrtb(x)
    while n:
        if n%2:y=mulb(x,y)
        x=mulb(x,x);n//=2
    return y
def sum_interval(ys,e):
    # e encloses p/2, extrema over a positive base interval and an exponent
    # interval occur at corners by monotonicity in each variable separately.
    low=high=0
    for y in ys:
        a,b,k=e
        x,z=power(y,a,k),power(y,b,k)
        low+=min(x[0],z[0]);high+=max(x[1],z[1])
    return low,high
def collision():
    # q=0, s=2+i. In arbitrary axes Q=ss^t/4-I, eigenvalues 1/4 and -1.
    # At z=1 the pencil has roots 1,1,i. For a nearby marked z, u,v are
    # a/2 +/- i*a/2*sqrt(4/|a|^2-1). Work in Q[i,sqrt(radicand)].
    s=Z(2,1);q=Z();m=s/2
    L=[]
    for t in [R(0),R(1,16),R(-1,16),R(1,2**30),R(-1,2**30)]:
        z=unit(t)
        a,b,f,g,k=pencil(s,q,z)
        assert a==s-z and 0<a.sq()<4 and a/a.bar()==b
        h=4/a.sq()-1
        # Each point is A + B*sqrt(h). The product of the two moving
        # vertices is b, the dot products are exact rational pairs.
        pts=[(z,Z()),(a/2,I*a/2),(a/2,-I*a/2)]
        def dotq(x,y):
            A,B=x;C,D=y
            return (dot(A,C)+h*dot(B,D),dot(A,D)+dot(B,C))
        def minus(x,y):return (x[0]-y[0],x[1]-y[1])
        def scale(c,x):return c*x[0],c*x[1]
        def sqr(x,y):return x*x+h*y*y,2*x*y
        def Q(x):return s*dot(s,x)/4-x
        ys=[]; yy=[]
        for X,U,V in cyclic(pts):
            assert dotq(X,X)==(1,0)
            if t:
                normal=scale(I,minus(U,V))
                height=dotq(normal,minus(U,(m,Z())))
                assert height[0]**2!=h*height[1]**2
                assert sqr(*height)==dotq(normal,tuple(Q(v) for v in normal))
            # Direct midpoint vector at double scale, including the double limit.
            w=minus(minus(scale(2,X),U),V)
            r,d=dotq(w,w);yy.append((r,d))
            l0,l1=bounds(r);v0,v1=sqrtb(bounds(d*d*h))
            ys.append((l0+v0,l1+v1) if d>=0 else (l0-v1,l1-v0))
        assert yy[0]==(f.x,0) and f.y==g.y==0 and yy[1]==(g.x,(k*I*a).x)
        assert yy[2]==(g.x,-(k*I*a).x) and (k*I*a).y==0
        assert all(0<lo<=hi for lo,hi in ys)
        if not t:
            assert a/2+I*a/2==I and a/2-I*a/2==1 and h==1
            assert sorted(ys)==[(2*W,2*W),(2*W,2*W),(8*W,8*W)]
        assert sum(r for r,d in yy)==3*(9-s.sq())==12 and sum(d for r,d in yy)==0
        L.append((z*b,ys))
    assert len(set(l for l,_ in L))==5
    # Compare near and far members, strictly enclosing the irrational sqrt(2).
    irr=isqrt(2**261) # floor(sqrt(2)/2 * 2^131)
    ee=[(1,1,2),(1,1,1),(3,3,1),(3,3,0),(2**13-1,2**13-1,13),(2**13+1,2**13+1,13),(irr,irr+1,131)]
    for e in ee:
        a,b=sum_interval(L[1][1],e),sum_interval(L[3][1],e)
        assert a[1]<b[0] or b[1]<a[0]
    # k may vanish even though the unmarked pair is distinct.
    a,b,f,g,k=pencil(Z(R(3,2)),Z(),Z(1))
    assert a*a-4*b==-R(15,4) and k==0 and f.x>0 and g.x>0
    # The exceptional quartic ellipse, here with vertical major axis,
    # has one equilateral member at z=-1 but is not the excluded circle.
    a,b,f,g,k=pencil(Z(2),Z(2),Z(-1))
    assert (a,b,f,g,k)==(1,1,9,9,0)
    # Truly equilateral case: any marked unit point gives equal medians.
    for z in [unit(R(i,11)) for i in range(10)]:
        a,b,f,g,k=pencil(Z(),Z(),z)
        assert (a,b,f,g,k)==(-z,z*z,9,9,0)
    print('Double limit (1,1,i), four adjacent finite-contact triples, vanishing split factor, isolated and full equilateral controls passed.')
    print('Disjoint certified J_p intervals on one fixed hyperbola at p=1/2, 1, 3, 6, 2 +/- 2^-12, sqrt(2). J_2 constant.')
if __name__=='__main__':
    geometry();traces();poles();collision()
    print('PASS')

