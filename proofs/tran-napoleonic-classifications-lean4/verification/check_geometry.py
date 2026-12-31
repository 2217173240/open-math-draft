"""Exact independent tests in standard Cartesian coordinates (no packages).
All square roots start from rationals. Multiplication extracts square factors by gcd.
The construction solves for the base product and the length of the normal component
from the isosceles condition and the actual angle, without the phase formula.
"""
from fractions import Fraction as F
from math import gcd
from functools import lru_cache

class Q:
    def __init__(self,v):
        self.d={k:a for k,a in v.items() if a} if isinstance(v,dict) else {1:F(v)} if v else {}
    def __add__(self,b):
        z=self.d.copy()
        for k,a in q(b).d.items():z[k]=z.get(k,0)+a
        return Q(z)
    __radd__=__add__
    def __neg__(self):return Q({k:-a for k,a in self.d.items()})
    def __sub__(self,b):return self+-q(b)
    def __rsub__(self,b):return q(b)+-self
    def __mul__(self,b):
        z={}
        for m,a in self.d.items():
            for n,x in q(b).d.items():
                g=gcd(m,n)
                k=m//g*(n//g)
                z[k]=z.get(k,0)+g*a*x
        return Q(z)
    __rmul__=__mul__
    def __truediv__(self,v):
        ((k,x),)=q(v).d.items()
        return self*Q({k:F(1)/(k*x)})
    def __rtruediv__(self,v):return q(v)/self
    def __eq__(self,t):return self.d==q(t).d
    def __repr__(self):
        return '+'.join(str(a)+('*sqrt('+str(k)+')' if k!=1 else '') for k,a in sorted(self.d.items())) or '0'
    def rational(self):
        assert set(self.d)<={1},self
        return self.d.get(1,F(0))
    def sign(self):
        assert len(self.d)<=1,self
        t=next(iter(self.d.values()),0)
        return (t>0)-(t<0)
def q(v):return v if isinstance(v,Q) else Q(v)
@lru_cache(None)
def sqrt(v):
    v=F(v)
    assert v>=0
    if not v:return Q(0)
    k=v.numerator*v.denominator
    m=1
    p=2
    while p*p<=k:
        while k%(p*p)==0:m*=p;k//=p*p
        p+=1
    ans=Q({k:F(m,v.denominator)})
    assert ans*ans==v
    return ans
def add(X,Y):return tuple(a+b for a,b in zip(X,Y))
def times(t,X):return tuple(t*a for a in X)
def diff(X,Y):return add(X,times(-1,Y))
def cross(X,Y):
    return tuple(X[i-2]*Y[i-1]-X[i-1]*Y[i-2] for i in range(3))
def dot(s,X,Y):return X[0]*Y[0]+s*(X[1]*Y[1]+X[2]*Y[2])
def det(A,B,C):return dot(1,A,cross(B,C))
def adjacent(xs):return list(zip(xs,xs[1:]+xs[:1]))
def flat(xs):return xs[0]==xs[1]==xs[2]

def trial(tag,s,c,p,q0,r,e,rho,branch,flip=None):
    c,p,q0,r=map(F,(c,p,q0,r))
    pp=[p,q0,r]
    assert all(2*c*c-1<v and s*(1-v)>0 for v in pp)
    w=sqrt(s*(1-r*r))
    d=sqrt(1+2*p*q0*r-p*p-q0*q0-r*r)
    A,B,C=(Q(1),Q(0),Q(0)),(Q(r),w,Q(0)),(Q(q0),s*(p-q0*r)/w,d/w)
    assert det(A,B,C)==d and d.sign()==1
    vertices=[A,B,C]
    edges=[(B,C),(C,A),(A,B)]
    ip=lambda U,V:dot(s,U,V)
    assert [ip(U,V) for U,V in edges]==pp and all(ip(Z,Z)==1 for Z in vertices)
    def erect(i,sign):
        p=pp[i]
        U,V=edges[i]
        # b is imposed by the original angle. Solve the unit norm for n independently.
        b=Q(1-(1-p)/(2*(1-c))) if s==1 else sqrt((1+p-2*c*c)/(2*(1-c*c)))
        n=(-s*sign)*sqrt((1+p-2*(b*b).rational())/(1-p))
        W=cross(U,V); N=(W[0],s*W[1],s*W[2])
        D=times(1/(1+p),add(times(b,add(U,V)),times(n,N)))
        assert ip(D,D)==1 and ip(D,U)==ip(D,V)==b
        assert det(D,U,V).sign()==-sign
        if s==1:
            L,R=diff(U,D),diff(V,D)
            assert ip(L,L)==ip(R,R) and ip(L,L).sign()==1 and ip(L,R)==c*ip(L,L)
            W=cross(diff(U,D),diff(V,D))
            if ip(W,U).sign()<0:W=times(-1,W)
            G=times(1/sqrt(ip(W,W).rational()),W)
            assert ip(G,G)==1 and ip(G,U)==ip(G,V)==ip(G,D) and ip(G,D).sign()==1
            assert det(G,U,V).sign()==-sign
            return D,G
        L,R=diff(U,times(b,D)),diff(V,times(b,D))
        assert D[0].sign()==1 and (b*b).rational()>1
        assert ip(L,D)==ip(R,D)==0 and ip(L,L)==ip(R,R) and ip(L,L).sign()==-1
        assert ip(L,R)==(2*c*c-1)*ip(L,L)
        return D,None
    def values(es):
        out=[erect(i,sign) for i,sign in enumerate(es)]
        P=[D for D,G in out]
        products=[ip(U,V) for U,V in adjacent(P)]
        G=[G for D,G in out]
        centres=[ip(U,V) for U,V in adjacent(G)] if s==1 else []
        if flat(products):
            u=products[0]
            assert det(*P)*det(*P)==(1-u)*(1-u)*(1+2*u)
            assert (u==1)==flat(P)
        return products,centres
    a,b=values([e]*3)
    inv,_=values([-e]*3)
    mixed,_=values([-e,e,e])
    assert a==[F(rho)]*3,(tag,a)
    if branch!='diagonal':assert not flat(inv),(tag,inv)
    if flip is not None:assert mixed==list(map(F,flip)),(tag,mixed)
    x,y,z=[sqrt((1+v)/(2*c*c)-1) for v in pp]
    G=1-x*y-y*z-z*x; H=x+y+z-x*y*z
    R=4*c**3
    if branch=='extra':
        assert x==y and x!=z
        h=c*c*x*x+(1-c)**2
        L=R*(c*c*x*x-(1-c)**2)/h; M=2*R*c*(1-c)*x/h
        assert a[0]==(1+p-2*c)/(2*(1-c))
        assert L*L+M*M==R**2 and M.sign()==1 and not flat(b)
        assert 1+sum(pp)==L*G+M*H and e*d==L*H-M*G
    elif branch=='principal':
        assert 1+sum(pp)==R*G and e*d==R*H and flat(b) and b[0]==-c/(1+c)
    elif branch=='hyper':
        assert 1+sum(pp)==-R*G and e*d==R*H and a[0]==c/(1-c)
    print(tag,'c',c,'sides',pp,'e',e,'products',a,'centres',b,'reversed',inv,'one flip',mixed)
def checks():
    trial('scalene',1,'1/2','-23/50','-17/50','-7/50',1,'47/50','principal',['341/1350','47/50','7/18'])
    trial('Tran 4.8',1,'1/2','-1/5','-1/5','7/10',1,'-1/5','extra',['7/10','-1/5','1/4'])
    trial('orthogonal',1,'1/5','-3/5','-3/5','9/25',1,0,'extra',[0,0,0])
    trial('inward',1,'1/3','-17/23','-17/23','59/69',-1,'-7/23','extra')
    trial('collapsed outer',1,'1/2','-1/3','-1/3','-1/3',1,1,'diagonal')
    trial('collapsed inner',1,'1/5','-37/75','-37/75','-37/75',-1,1,'diagonal')
    trial('great circle',1,'1/2','1/3','1/3','1/3',1,'-1/2','diagonal')
    trial('hyper outer',-1,'2/3','14/9','14/9','77/27',1,2,'hyper',['38/23',2,'26/23'])
    trial('hyper inner',-1,'2/3','8/3','8/3',11,-1,2,'hyper')
    trial('hyper critical',-1,'1/2',2,2,2,-1,1,'diagonal')
    trial('hyper critical outer',-1,'1/2',2,2,2,1,'47/27','diagonal')
    trial("two roots 1",1,"2/3","1/45","1/45","113/135",-1,"-7/15","extra")
    trial("two roots 2",1,"2/3","1/45","1/45","-1/54",-1,"-7/15","extra")
    trial("exceptional boundary",1,"2/3",0,0,"1/3",-1,"-1/2","extra")
    # An equality at the side threshold is degenerate, and above it the
    # squared normal coefficient is negative.
    for c in (F(1,5),F(1,2),F(3,4)):
        p=2*c*c-1
        b=1-(1-p)/(2*(1-c))
        assert 1+p-2*b*b==0 and b==-c
        p-=c*c
        b=1-(1-p)/(2*(1-c))
        assert 1+p-2*b*b<0
    print('All coordinate, tangent, orientation, determinant and boundary assertions passed.')
if __name__=='__main__':checks()
