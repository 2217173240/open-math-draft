"""Small deterministic rational checks. No numerical tolerances or external packages."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import prod
O=(0,0)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def scale(c,a):return c*a[0],c*a[1]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def sq(a):return dot(a,a)
def inv(a):return F(a[0],sq(a)),F(-a[1],sq(a))
def cyclic(z):return [z[i:]+z[:i] for i in range(4)]
def orient(a,b,c):return det(sub(b,a),sub(c,a))
def intersects(a,b,c,d):
    if any(max(a[i],b[i])<min(c[i],d[i]) or max(c[i],d[i])<min(a[i],b[i]) for i in range(2)):return False
    return orient(a,b,c)*orient(a,b,d)<=0 and orient(c,d,a)*orient(c,d,b)<=0
def sigma(z):
    a,b,c,d=z;f=sub(d,a);g=sub(b,c)
    A=add(mul(b,f),mul(a,g));B=add(mul(mul(b,c),f),mul(mul(a,d),g))
    C=add(f,g);D=add(mul(c,f),mul(d,g))
    assert A==D and mul(A,D)!=mul(B,C)
    def act(v):
        u,w=(A,C) if v is None else (sub(mul(A,v),B),sub(mul(C,v),D))
        if w==O:assert u!=O;return None
        return mul(u,inv(w))
    assert [act(x) for x in z]==z[2:]+z[:2]
    if C!=O:assert act(mul(D,inv(C))) is None
    return act
def data(z,v):
    rows=cyclic(z)
    simple=len(set(z))==4 and not any(intersects(*row) for row in rows[:2])
    t=[orient(v,a,b) for a,b,_,_ in rows]
    l=[sq(sub(a,b)) for a,b,_,_ in rows]
    T=[orient(a,b,c) for a,b,c,_ in rows]
    N=sum(x*prod(t[i+1:]+t[:i]) for i,x in enumerate(l))
    e=sum(F(x,2*y) for x,y in zip(l,t) if y)
    assert T[0]+T[2]==T[1]+T[3]==sum(t)
    if simple:assert T[0]*T[2]>0 or T[1]*T[3]>0
    if all(t):assert 2*e*prod(t)==N
    return simple,t,l,T,N,e if all(t) else None,e
def fmt(xs):return '('+', '.join(map(str,xs))+')'
stats=Counter();weak=[]
def fixed(z,v,label=None):
    simple,t,l,T,N,e,totalized=data(z,v)
    w=[inv(sub(x,v)) for x in z];p,q,r,s=w
    assert add(p,r)==add(q,s)
    R=list(map(sq,w))
    D=det(sub(q,p),sub(s,p))
    for i,(p,q,r,s) in enumerate(cyclic(w)):
        a,b=sub(q,p),sub(s,p)
        A,B,C=sq(a),sq(b),dot(a,b)
        x,y,X,Y=det(p,b),det(a,p),det(r,b),det(a,r)
        G=A*x*X+B*y*Y
        U=T[i]*sq(p)*sq(q)*sq(r);V=T[(i+2)%4]*sq(r)*sq(s)*sq(p)
        assert X==x+D and Y==y+D and D==det(a,b) and A*B==C*C+D*D
        assert U==X*dot(a,p)+y*dot(b,r) and V==x*dot(a,r)+Y*dot(b,p)
        assert U+V==2*D*dot(p,r) and D*U==G+2*C*X*y and D*V==G+2*C*x*Y
        assert N*prod(R)**2==D*G
        assert D*G*(U+V)==D*D*U*V+G*G-4*C*C*x*X*y*Y>=D*D*U*V
        assert t[i]*sq(p)*sq(q)==-det(p,q) and l[i]*sq(p)*sq(q)==A
    if simple:
        assert D and N*sum(t)>0
        assert t.count(0)<=1 and (e is None or e!=0)
        if sum(t)>0 and 0 in T and all(t) and not weak:weak.append((z,v,w))
    if label:
        print(label,'v',fmt(v),'simple',simple,'D',D,'2A',fmt(t),'turns',fmt(T),
              'length^2',fmt(l),'N',N,'ell',e,'with division by zero set to zero',totalized)
    return simple,t,l,T,N,e,totalized
def test(w,label=None):
    z=list(map(inv,w))
    f=sigma(z)
    mid=add(w[0],w[2])
    other=scale(2,inv(mid)) if mid!=O else None
    assert f(O)==O and f(other)==other and other!=O
    out=[]
    for i,v in enumerate((O,other)):
        if v is None:
            if label:print(label,'other fixed point is infinity')
            stats['infinity']+=1;continue
        row=fixed(z,v,None if label is None else label+str(i));out.append(row)
        simple,t,l,T,N,e,total=row
        stats['finite']+=1
        if simple:
            stats['simple']+=1
            stats['reversed' if sum(t)<0 else 'ccw']+=1
            if 0 in T:stats['weak']+=1
            if e is None:stats['poles']+=1
            if e is None and not total:stats['zero by totalization only']+=1
            if e is not None and e*sum(t)<0:stats['negative after orientation normalization']+=1
        elif e==0:stats['crossed zero']+=1
    return out
def controls():
    w=[(-1,2),(1,2),(1,4),(-1,4)]
    row=test(w,'negative-')
    assert all(x>0 for x in row[0][3]) and row[0][5]==F(-7,4)
    assert row[1][5]==F(28,5)
    both=test([(1,1),(2,1),(2,2),(1,2)],'two-reversed-')[0]
    assert min(both[3])>0 and sum(t<0 for t in both[1])==2 and both[5]==F(1,2)
    rev=test([w[0],w[3],w[2],w[1]],'reverse-')
    for u,v in zip(row,rev):assert u[5]==-v[5] and u[4]==-v[4]
    p=test([(0,1),(1,1),(1,2),(0,2)],'pole-')[0]
    assert p[0] and min(p[3])>0 and p[4]==F(1,800) and p[5] is None
    p=test([(0,1),(1,2),(1,3),(0,2)],'totalized-')[0]
    assert p[0] and p[5] is None and p[6]==0
    z=test([(0,1),(2,-1),(3,-1),(1,1)],'crossing-')[0]
    assert not z[0] and z[5]==0
    z=test([(0,1),(1,1),(3,1),(2,1)],'collinear-inverses-')[0]
    assert not z[0] and z[5]==0
    z=test([(1,0),(2,0),(4,0),(3,0)],'collinear-through-origin-')[0]
    assert not z[0] and z[5] is None and z[1]==[0]*4
    test([(-1,-1),(1,-1),(1,1),(-1,1)],'parallelogram-')
    z=[(-3,-3),(-1,-3),(-2,-2),(-3,-2)]
    s,t,l,T,N,e,_=data(z,O)
    a,b,c=(sub(x,z[0]) for x in z[1:])
    circle=sq(a)*det(b,c)+sq(b)*det(c,a)+sq(c)*det(a,b)
    assert circle==2
    print('nonfixed',z,'incircle translated to first vertex',circle,'2A',t,'length^2',l,'turns',T,'ell',e,'sigma(0)',fmt(sigma(z)(O)))
    assert s and min(T)>0 and e==0 and sigma(z)(O)!=O
    stats.clear();weak.clear()
if __name__=='__main__':
    controls()
    directions=[d for d in product(range(-1,2),repeat=2) if d!=O]
    for p in product(range(-2,3),repeat=2):
        for a,b in product(directions,repeat=2):
            w=[p,add(p,a),add(add(p,a),b),add(p,b)]
            if O not in w and len(set(w))==4:test(w)
    assert stats['finite']==2008 and stats['simple']==1880 and stats['weak']==448
    assert stats['poles']==480 and stats['infinity']==8
    print('Enumeration excluding named controls:',dict(stats))
    z,v,w=weak[0];print('weak regular w:',list(map(fmt,w)));fixed(z,v,'weak')
