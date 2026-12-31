"""Independent face enumeration and direct rational interpolation by oriented areas."""
from fractions import Fraction as F
from itertools import combinations,product
def V(*xs):return tuple(map(F,xs))
def add(*xs):return tuple(map(sum,zip(*xs)))
def mul(c,x):return tuple(c*a for a in x)
def sub(x,y):return add(x,mul(-1,y))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cross(x,y):return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
def det(x,y,z):return dot(x,cross(y,z))
def mix(t,x,y):return add(mul(1-t,x),mul(t,y))
P=dict(zip('ABCDE',[V(-F(1,16),-F(1,4),0),V(F(1,8),F(1,2),0),V(-F(1,16),F(1,4),0),V(F(1,8),-F(1,2),-F(3,2)),V(F(1,8),-F(1,2),F(3,2))]))
H=dict(zip(P,V(1,1,0,0,0)))
origin=V(0,0,0);star=V(F(1,8),-F(1,130),0);u0=F(32,65);goal=F(2534,195)
faces={}
def matrix(J,x):return [sub(P[i],x) for i in J]
def vol6(J,x):return det(*matrix(J,x))
for i,j,k in combinations(P,3):
    omit=''.join(t for t in P if t not in [i,j,k]);J=i+j+k
    vals=[vol6(J,P[t]) for t in omit]
    assert all(vals)
    if vals[0]*vals[1]<0:
        print('not supporting',J,*vals); continue
    if vals[0]<0:J=i+k+j
    assert all(vol6(J,P[t])>0 for t in omit)
    faces[omit]=J
    print('omit',omit,'face',J,'6V at O',vol6(J,origin),'at excluded',*(vol6(J,P[t]) for t in omit))
assert sorted(faces)==['AC','AD','AE','BC','BD','BE']
w={ij:vol6(J,origin)/6 for ij,J in faces.items()}
vol=sum(w.values());print('volume',vol);assert vol==F(9,64)
def solve(J,x,u):
    m=matrix(J,x); a=det(*m)
    rhs=[H[i]-u for i in J]
    g=mul(1/a,add(*(mul(rhs[i],cross(m[(i+1)%3],m[(i+2)%3])) for i in range(3))))
    assert [dot(g,v) for v in m]==rhs
    return g
def direct(x,u):
    d={ij:vol6(J,x)/6 for ij,J in faces.items()}
    assert min(d.values())>0 and sum(d.values())==vol
    return sum(d[ij]*dot(g,g) for ij,J in faces.items() for g in [solve(J,x,u)])/vol
def harm(x):
    c=direct(x,0);p=direct(x,1);m=direct(x,-1)
    a=(p+m)/2-c; b=(p-m)/2
    assert a>0
    u=-b/(2*a)
    assert direct(x,u)==c-a*u*u
    return u,direct(x,u)
print('support data from the actual triangles')
certificate={}
for ij,J in sorted(faces.items()):
    a=solve(J,origin,0); n=sub(a,solve(J,origin,1))
    w0=w[ij]/vol
    d=1-dot(n,star); alpha=u0-dot(a,star)
    r=alpha/d if d else F(1,2)
    assert d==vol6(J,star)/vol6(J,origin) and alpha==r*d
    print(ij,J,'w',w0,'A',*a,'n',*n,'norm2',dot(n,n),'r',r,'s*',d)
    certificate[ij]=(a,n,w0,r)
def check(x,u):
    energy=direct(x,u);ll=rest=0
    for ij,(a,n,w0,r) in certificate.items():
        s=1-dot(n,x);alpha=u-dot(a,x)
        assert s>0 and w0*s==vol6(faces[ij],x)/(6*vol)
        assert sub(a,mul(alpha/s,n))==solve(faces[ij],x,u)
        ll+=w0*(dot(a,a)*s-2*dot(a,n)*alpha+dot(n,n)*(2*r*alpha-r*r*s))
        rest+=w0*dot(n,n)*(alpha-r*s)**2/s
    assert ll==goal+F(782,585)*(1-8*x[0]) and energy==ll+rest and ll>goal
    return energy
print('origin energy',check(origin,F(1,2)),harm(origin))
for m in [2,10,100,1000,10000,100000]:
    t=F(1,m);x=mix(t,star,origin);u=(1-t)*u0+t/2
    optimum,eff=harm(x);e=check(x,u)
    assert goal<check(x,optimum)==eff<=e<=goal+t*(direct(origin,F(1,2))-goal)
    print('t',t,'harmonic',optimum,'reduced gap',eff-goal,'trial gap',e-goal)
print('boundary with trace',sum(vol6(J,star)*dot(solve(J,star,u0),solve(J,star,u0))/(6*vol) for J in faces.values() if vol6(J,star)))
samp=0
for coeff in product((1,2,3),repeat=5):
    x=mul(F(1,sum(coeff)),add(*(mul(t,p) for t,p in zip(coeff,P.values()))))
    for u in [F(2),-F(1),harm(x)[0]]:check(x,u);samp+=1
print('checked',samp,'independent positive combinations and arbitrary or minimizing lifts')
