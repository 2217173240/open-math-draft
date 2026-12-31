"""Independent, standard-library exact check. Start with original lattice vertices.
Solve both roots, including irrational coordinates. Never sample a reciprocal
parallelogram to generate the sweep. No floating point, CAS or solver imports."""
from itertools import permutations,product
from collections import Counter
from math import prod,isqrt,lcm
from fractions import Fraction as F

def sgn(a):return (a>0)-(a<0)
def combine(sa,sb,cmp): # sign of a+b from their signs and sign(a²-b²)
    return sb if sa==0 else sa if sb==0 or sa==sb else sa*cmp
class R:
    # a+b*S+c*X+d*Y with S=sqrt(m^2+n^2), X+iY=2 sqrt(m+in).
    # Signs are exact even in reducible or rational cases. No inverses needed.
    __slots__=('v',)
    def __init__(self,a,b=0,c=0,d=0):self.v=(a,b,c,d)
    def __add__(self,t):
        a,b,c,d=self.v
        if isinstance(t,int):return R(a+t,b,c,d)
        e,f,g,h=t.v
        return R(a+e,b+f,c+g,d+h)
    __radd__=__add__
    def __neg__(self):
        a,b,c,d=self.v
        return R(-a,-b,-c,-d)
    def __sub__(self,t):return self+-t
    def __rsub__(self,t):return -self+t
    def __mul__(self,t):
        a,b,c,d=self.v
        if isinstance(t,int):return R(t*a,t*b,t*c,t*d)
        e,f,g,h=t.v
        return R(a*e+b*f*H+2*m*(c*g-d*h)+2*n*(c*h+d*g),
                 a*f+b*e+2*(c*g+d*h),
                 a*g+c*e+m*(b*g+c*f)+n*(b*h+d*f),
                 a*h+d*e+n*(b*g+c*f)-m*(b*h+d*f))
    __rmul__=__mul__
    def sign(self):
        a,b,c,d=self.v
        def q(u,v):return combine(sgn(u),sgn(v),sgn(u*u-v*v*H))
        sx=1 if n or m>0 else 0
        sy=sgn(n) if n else int(m<0)
        side=combine(sgn(c)*sx,sgn(d)*sy,q((c*c+d*d)*m,c*c-d*d))
        return combine(q(a,b),side,q(a*a+b*b*H-2*m*(c*c-d*d)-4*n*c*d,
                                    2*(a*b-c*c-d*d)))
def sign(v):return v.sign() if isinstance(v,R) else sgn(v)
def zero(u):return all(sign(t)==0 for t in u)
def times(u,v):return (u[0]*v[0]-u[1]*v[1],u[1]*v[0]+u[0]*v[1])
def minus(u,v):return (u[0]-v[0],u[1]-v[1])
def plus(u,v):return (u[0]+v[0],u[1]+v[1])
def scale(u,t):return u[0]*t,u[1]*t
def dot(u,v):return u[0]*v[0]+u[1]*v[1]
def cross(u,v):return u[0]*v[1]-u[1]*v[0]
def norm(u):return dot(u,u)
def ring(z,i):return z[i%4]
def met(a,b,c,d):
    # Solve a+t*e=c+u*f. Classify the parallel case by projection.
    e,f,g=minus(b,a),minus(d,c),minus(c,a)
    h=cross(e,f)
    if h:
        t,u=F(cross(g,f),h),F(cross(g,e),h)
        return 'proper' if 0<t<1 and 0<u<1 else 'touch' if 0<=t<=1 and 0<=u<=1 else ''
    if cross(g,e):return ''
    p,q=sorted([dot(g,e),dot(minus(d,a),e)])
    return 'parallel contact' if q>=0 and p<=norm(e) else ''
def shape(z):
    if len(set(z))!=4:return 'duplicate'
    a,b,c,d=z
    k=met(a,b,c,d) or met(b,c,d,a)
    E=[minus(ring(z,i+1),z[i]) for i in range(4)]
    turns=[cross(E[i],ring(E,i+1)) for i in range(4)]
    overlap=any(t==0 and dot(E[i],ring(E,i+1))<0 for i,t in enumerate(turns))
    assert not (overlap and not k)
    if k:return k
    assert any(turns[i]*turns[i+2]>0 for i in (0,1))
    if 0 in turns:return 'straight'
    return 'concave' if min(turns)<0<max(turns) else 'convex'
def matrix(z):
    a,b,c,d=z
    # Read off the coefficients of the author's uncollected map (26).
    da,bc=minus(d,a),minus(b,c)
    ab=plus(times(b,da),times(a,bc))
    bb=plus(times(times(b,c),da),times(times(a,d),bc))
    cb=plus(bc,da)
    db=plus(times(c,da),times(d,bc))
    assert ab==db
    disc=minus(times(ab,db),times(bb,cb))
    assert not zero(disc)
    fold=(1,0)
    for i,u in enumerate(z):
        fold=times(fold,minus(u,ring(z,i+1)))
        den=minus(times(cb,u),db)
        assert not zero(den) and times(den,ring(z,i+2))==minus(times(ab,u),bb)
    assert fold==disc
    if not zero(cb):
        # At v=db/cb the reciprocal cannot be treated as zero.
        assert not zero(minus(times(ab,db),times(bb,cb)))
    return ab,bb,cb,disc
def roots(z):
    global m,n,H
    a,b,c,d=z
    L,M,K,(m,n)=matrix(z)
    H=m*m+n*n
    if zero(K):
        assert plus(a,c)==plus(b,d)
        yield plus(a,c),2
        return
    for branch in (-1,1):
        radical=(R(0,0,branch,0),R(0,0,0,branch))
        assert zero(minus(times(radical,radical),(4*m,4*n)))
        u=times(plus(scale(L,2),radical),(K[0],-K[1]))
        h=2*norm(K) # v=u/h
        yield u,h
def verify(z,kind,u,h):
    a,b,c,d=z
    L,M,K,_=matrix(z)
    bot=minus(times(K,u),scale(L,h))
    top=minus(times(L,u),scale(M,h))
    assert not zero(bot) and zero(minus(times(bot,u),scale(top,h)))
    S=[minus(scale(q,h),u) for q in z]
    assert not any(zero(t) for t in S)
    # Separate construction by conjugating a,c to 0,infinity.
    # (v-a)^2 (b-c)(d-c) = (v-c)^2 (b-a)(d-a).
    assert zero(minus(times(times(S[0],S[0]),times(minus(b,c),minus(d,c))),
                      times(times(S[2],S[2]),times(minus(b,a),minus(d,a)))))
    E=[scale(minus(ring(z,i+1),z[i]),h) for i in range(4)]
    T=[cross(S[i],ring(S,i+1)) for i in range(4)]
    shoelace=sum(cross(z[i],ring(z,i+1)) for i in range(4))
    assert not sign(sum(T)-h*h*shoelace)
    # Scaled by h^8. Evaluate the assembly of (9) at the four spokes directly.
    cof=[prod(T[:i]+T[i+1:]) for i in range(4)]
    U=sum(dot(E[i],ring(S,i+1))*cof[i]-dot(E[i-1],S[i-1])*cof[i-1] for i in range(4))
    N=sum(norm(E[i])*cof[i] for i in range(4))
    assert not sign(U-N)
    P=prod(T); signs=[sign(t) for t in T]
    assert sign(P)==prod(signs)
    if kind in ('straight','convex','concave'):
        assert sign(U)*sgn(shoelace)==1 and signs.count(0)<=1
        counts['simple finite']+=1
        counts['orientation '+str(sgn(shoelace))]+=1
        counts['simple '+kind+' '+('regular' if sign(P) else 'pole')]+=1
        if not sign(P):assert sign(cof[signs.index(0)])!=0
        else:
            assert sign(U)*sign(P)==sgn(shoelace)*prod(signs)
            counts['opposite signs to area '+str(sign(U)*sign(P)!=sgn(shoelace))]+=1
        if isqrt(H)**2!=H:counts['simple roots with irrational discriminant modulus']+=1
    elif sign(P) and not sign(U):counts['excluded regular zeros']+=1
    return sgn(shoelace),sign(P),sign(U)
def grid():
    seen={}
    for z in permutations(product(range(-1,2),repeat=2),4):
        k=shape(z)
        counts['inputs '+k]+=1
        rows=[verify(z,k,u,h) for u,h in roots(z)]
        counts['finite']+=len(rows)
        counts['infinite']+=2-len(rows)
        # The matrix coefficients are unchanged by b<->d, so the branch order agrees.
        back=(z[0],z[3],z[2],z[1])
        if back in seen:assert seen[back]==[(-a,b,-c) for a,b,c in rows]
        seen[z]=rows
    assert len(seen)==3024 and counts['finite']+counts['infinite']==6048
    for k in sorted(counts):print(k,counts[k])
def rational(z,v):
    # Additional direct checks, with v a rational complex pair in the original scale.
    T=[];L=[];turns=[];weights=[];unsigned=[]
    for i,p in enumerate(z):
        q,r=ring(z,i+1),ring(z,i+2)
        t=cross(minus(p,v),minus(q,v));T.append(t)
        e=minus(q,p);L.append(norm(e));turns.append(cross(e,minus(r,q)))
        if t:
            x,y=dot(minus(p,q),minus(v,q)),dot(e,minus(v,p))
            weights.extend([F(x,2*t),F(y,2*t)])
            unsigned.extend([F(x,2*abs(t)),F(y,2*abs(t))])
    N=sum(l*prod(T[:i]+T[i+1:]) for i,l in enumerate(L))
    return (T,L,turns,N,sum(weights) if all(T) else None,sum(weights),sum(unsigned))
def controls():
    O=(0,0)
    for label,w,ell,numer in [
        ('exterior',[(-1,2),(1,2),(1,4),(-1,4)],F(-7,4),None),
        ('pole1',[(0,1),(1,1),(1,2),(0,2)],None,F(1,800)),
        ('pole2',[(0,1),(1,2),(1,3),(0,2)],None,F(1,20000)),
        ('cross',[(0,1),(2,-1),(3,-1),(1,1)],0,0),
        ('cross-line',[(0,1),(1,1),(3,1),(2,1)],0,0),
        ('flat',[(1,0),(2,0),(4,0),(3,0)],None,0),
        ('straight',[(-2,-2),(-2,-1),(-3,0),(-3,-1)],F(1,6),None)]:
        z=[(F(x,x*x+y*y),F(-y,x*x+y*y)) for x,y in w]
        fact=lcm(*(t.denominator for p in z for t in p))
        Z=[tuple(int(t*fact) for t in p) for p in z];k=shape(Z)
        assert zero(matrix(Z)[1])
        t,l,turn,N,value,total,ab=rational(z,O)
        assert value==ell and (numer is None or N==numer)
        print(label,k,'fans',*t,'L',*l,'turns',*turn,'N',N,'ell',value,'totalized',total,'unsigned',ab)
        if label=='exterior':
            assert ab==F(11,4) and min(turn)>0
            v=(0,F(-1,3))
            assert rational(z,v)[4]==F(28,5)
            L,M,K,_=matrix(z)
            assert times(v,minus(times(K,v),L))==minus(times(L,v),M)
            assert rational(z[::-1],O)[4]==-ell and rational(z[::-1],v)[4]==F(-28,5)
            print('other root',v,'ell',rational(z,v)[4])
        if label=='pole2':assert total==0 and k=='convex'
        if label.startswith('pole'):
            j=t.index(0);e=minus(z[(j+1)%4],z[j])
            for delta in (F(-1,10**9),F(1,10**9)):
                v=(-delta*e[1],delta*e[0]);fan=rational(z,v)
                assert fan[0][j]==delta*l[j] and abs(fan[4]-1/(2*delta))<100
    z=[(-3,-3),(-1,-3),(-2,-2),(-3,-2)]
    L,M,K,_=matrix(z)
    assert shape(z)=='convex' and rational(z,O)[4]==0 and times(L,(-19,-7))==scale(M,5)
    # A projective pole at 0 with every fan area nonzero. Quotient totalization
    # would add a bogus root at 0. The denominator guard excludes it.
    z=[(-3,-3),(0,-3),(-1,-2),(-3,-1)]
    L,M,K,_=matrix(z)
    assert shape(z)=='convex' and zero(L) and not zero(M) and all(rational(z,O)[0])
    print('sigma denominator zero at origin, valid fan',rational(z,O)[0],'top',scale(M,-1))
    assert shape([(0,0),(2,0),(1,0),(1,1)])=='touch'
    assert shape([(0,0),(1,0),(1,1),(1,0)])=='duplicate'
    assert shape([(0,0),(1,0),(2,0),(3,0)])=='parallel contact'
    print('undefined, nonfixed, touch, duplicate and collinear controls passed')
if __name__=='__main__':
    counts=Counter()
    grid()
    controls()
    print('PASS')
