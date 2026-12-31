"""Coefficientwise checks over Z[p1,p2,a1,a2,b1,b2] with no sign or rank assumptions.
A polynomial is a map from sorted monomial words to integer coefficients."""
from math import prod
class Poly(dict):
    def __init__(self,x):
        if isinstance(x,int):x={'':x}
        if isinstance(x,str):x={x:1}
        super().__init__((i,c)for i,c in x.items() if c)
    def __add__(self,x):
        z=dict(self)
        for k,v in Poly(x).items():z[k]=z.get(k,0)+v
        return Poly(z)
    __radd__=__add__
    def __neg__(self):return Poly({k:-v for k,v in self.items()})
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return x+(-self)
    def __mul__(self,x):
        z={}
        for i,c in self.items():
            for j,d in Poly(x).items():
                ij=''.join(sorted(i+j)); z[ij]=z.get(ij,0)+c*d
        return Poly(z)
    __rmul__=__mul__
def sq(x):return x*x
def dot(z,t):return z[0]*t[0]+z[1]*t[1]
def cross(z,t):return z[0]*t[1]-z[1]*t[0]
def mul(z,t):return (z[0]*t[0]-z[1]*t[1],z[0]*t[1]+z[1]*t[0])
def sub(z,t):return (z[0]-t[0],z[1]-t[1])
def add(z,t):return (z[0]+t[0],z[1]+t[1])
def scaled_turn(p,q,r):
    # Multiply both differences 1/q-1/p and 1/r-1/p by the same complex pqr.
    return cross(mul(sub(p,q),r),mul(sub(p,r),q))
def check(k,l,r):
    assert not l-r,k
    print(k,'degree',max(map(len,l)),'monomials after combining',len(l))
p,a,b=[tuple(map(Poly,s)) for s in ('uv','ab','cd')]
q=add(p,a);s=add(p,b);r=add(q,b)
z=[p,q,r,s]
L=[dot(sub(z[i],z[i-1]),sub(z[i],z[i-1])) for i in (1,2,3,0)]
t=[-cross(z[i-1],z[i]) for i in (1,2,3,0)]
U=scaled_turn(p,q,r);V=scaled_turn(r,s,p)
N=sum(L[i]*prod(t[:i]+t[i+1:]) for i in range(4))
A=dot(a,a);B=dot(b,b);C=dot(a,b);D=cross(a,b)
x=cross(p,b);y=cross(a,p);X=cross(r,b);Y=cross(a,r)
G=A*x*X+B*y*Y
assert t==[y,-X,-Y,x] and L==[A,B,A,B] and X==x+D and Y==y+D
check('Gram',A*B,sq(C)+sq(D))
check('(4)',N,D*G)
check('(5a)',U,X*dot(p,a)+y*dot(r,b))
check('(5b)',V,x*dot(r,a)+Y*dot(p,b))
for i in range(2):check('(6)',D*p[i],x*a[i]+y*b[i])
check('sum',U+V,2*D*dot(p,r))
check('DU',D*U,G+2*C*X*y)
check('DV',D*V,G+2*C*x*Y)
check('(7)',N*(U+V),sq(D)*U*V+sq(G)-4*sq(C)*x*X*y*Y)
check('bracket',sq(G)-4*sq(C)*x*X*y*Y,sq(A*x*X-B*y*Y)+4*sq(D)*x*X*y*Y)
print('PASS')
