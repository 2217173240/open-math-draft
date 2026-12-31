"""Independent exact diagnostics. No imports from Wave 9c or from a CAS."""
from fractions import Fraction as F
from itertools import product

def neg(a): return (-a[0],-a[1])
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return add(a,neg(b))
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scale(r,p): return (r*p[0],r*p[1])
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def sq(a): return dot(a,a)
def conj(a): return (a[0],-a[1])
def div(a,b): return scale(1/sq(b),mul(a,conj(b)))
def point(t):
    return ((1-t*t)/(1+t*t),2*t/(1+t*t))

def calc(s,u,t,n):
    a=[F(3),6*s,18*(s*s-u)]
    for j in range(3,n+1):
        a.append(6*s*a[-1]-9*(s*s+u)*a[-2]+(4*s**3+36*u*(s-6*t))*a[-3])
    return a

def test_finite_contact():
    seen=set(); bad=0; count=0; extra=0; poles=0
    # These rational triangles sit on the unit circle. Choose q to vary the conic.
    for t,q in product([F(3,4),F(1,4),F(2),F(3,2),F(1),F(7,5)],
                       [F(i,10) for i in range(-20,31)]+[F(9,25)]):
        z=(F(1),F(0)); u=point(t); v=conj(u)
        alpha=u[0]; m=(1+2*alpha-q)/2
        A=(1-q)**2/4; B=(q-alpha)*(1+alpha)
        if not A or not B or A<B:continue
        c=(m,F(0)); side_ext=False; infinite=False
        for x,y in [(z,u),(u,v),(v,z)]:
            n=(y[1]-x[1],x[0]-y[0])
            h=dot(sub(x,c),n)
            assert h*h==A*n[0]**2+B*n[1]**2
            if not h:
                assert B<0
                infinite=True; continue
            X,Y=(A*n[0]/h,B*n[1]/h)
            assert X**2/A+Y**2/B==1
            for w in (x,y):
                assert (w[0]-m)*X/A+w[1]*Y/B==1
            r=dot(sub(add(c,(X,Y)),x),sub(y,x))/sq(sub(y,x))
            side_ext|=not F(0)<=r<=F(1)
        if infinite:bad+=1;continue
        seen.add("circle" if A==B else "ellipse" if B>0 else "hyperbola")
        count+=1;extra+=side_ext
        s=2*m
        assert q==m*m-(A-B)
        assert 1+q*q-s*s+2*m*m-2*(A+B)==0
        for x,y,w in [(z,u,v),(u,v,z),(v,z,u)]:
            b=div(add(sub(mul(x,x),scale(s,x)),(q,F(0))),
                  add(sub((F(1),F(0)),scale(s,x)),scale(q,mul(x,x))))
            a=sub(add((s,F(0)),scale(q,mul(x,b))),x)
            assert b==mul(y,w) and a==add(y,w)
            f=mul(sub(scale(2,x),a),sub(scale(2,conj(x)),div(a,b)))
            assert f==(sq(sub(sub(scale(2,x),y),w)),0)
            poles+=1
    assert seen=={"circle","ellipse","hyperbola"} and bad and extra
    print("Finite tangent examples",count,"including extensions",extra,
          "asymptotic candidates excluded",bad,"vertex evaluations",poles)

def test_medians():
    pts=[point(F(j,5)) for j in [-12,-7,-5,-2,0,1,3,8,19]]
    count=0
    for z,u,v in product(pts,repeat=3):
        if len({z,u,v})!=3:continue
        pairs=[(z,u,v),(u,v,z),(v,z,u)]
        h=add(z,add(u,v));lam=mul(z,mul(u,v))
        s=9-sq(h);U=27-18*sq(h)-sq(h)**2+8*div(mul(h,mul(h,h)),lam)[0]
        area=F(1)
        for x,y,_ in pairs:area*=sq(sub(x,y))
        assert U==area and 3*U<=s*s
        vals=[2*sq(sub(sub(scale(2,x),y),w)) for x,y,w in pairs]
        M=calc(s,U,F(1),14)
        for i,m in enumerate(M):
            assert sum(y**i for y in vals)==m
            count+=1
    print("Direct median moments on rational scalene and isosceles triples",count)

def test_comparison():
    checks=0
    for t in [F(0),F(1,9),F(1),F(13,10),F(2),F(29,10),F(299,100)]:
        s=9-t*t;cap=(3-t)**3*(1+t)
        a=2*(3-t)**2;b=2*(3-t)*(3+2*t);e=6*(t-1)**2
        last=None
        for v in [F(0),F(1,13),F(2),F(33),F(200),F(500)]:
            M=calc(s,cap-v/9,F(1),32)
            P=[y-a*x for x,y in zip(M,M[1:])]
            Q=[y-b*x for x,y in zip(P,P[1:])]
            assert P[0]==12*t*(3-t) and Q[0]==2*v
            for n in range(len(Q)-1):
                assert Q[n+1]==b*Q[n]+v*(P[n]+e*M[n])
                assert min(M[n],P[n],Q[n])>=0
                if last:assert last[n+2]<M[n+2]
                checks+=1
            last=M
    print("Nonnegative recurrence and strict comparison checks",checks)

def test_derivative():
    # Extract [U] exactly at S=1 by finite differences. Each recurrence step raises
    # degree in U by at most one, so derivatives through order n suffice for M_n.
    checks=0
    for h in [F(0),F(-5,3),F(1,4),F(2)]:
        vals=[calc(F(1),F(i),h,32) for i in range(33)]
        for n in range(1,33):
            rows=[v[n] for v in vals[:n+1]]
            d=F(0)
            for k in range(1,n+1):
                rows=[b-a for a,b in zip(rows,rows[1:])]
                d+=(-1)**(k-1)*rows[0]/k
            assert d==-n*(9*(n-1)+(6*4**n-72*n+48)*h)
            if n>=3:
                assert 2*3**n<4**n
                assert 6*4**n-72*n+48>0
            checks+=1
    print("Independent finite-difference derivatives",checks)

if __name__=="__main__":
    test_finite_contact()
    test_medians()
    test_comparison()
    test_derivative()
    print('PASS')
