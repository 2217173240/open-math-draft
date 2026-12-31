"""Recover the Gram matrix of constructed apices without constructing Cartesian axes.
Uses products with A, B and C and solves in the input basis. Standard library only.
"""
from fractions import Fraction as F
from math import isqrt

def root(a):
    assert a >= 0
    r = F(isqrt(a.numerator), isqrt(a.denominator))
    assert r*r == a, a
    return r

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def det(g):
    a,b,c=g
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))

def solve(g,col):
    # Cramer's rule gives point coordinates in the input basis.
    return [det([col if j==i else g[j] for j in range(3)])/det(g) for i in range(3)]

def image(s,c,pqr,sign):
    p,q,r=pqr
    G=[[F(1),r,q],[r,F(1),p],[q,p,F(1)]]
    D=det(G)
    assert D>0
    proj,coordinates,scales=[],[],[]
    for i,u in enumerate(pqr):
        assert s*(1-u)>0 and 1+u>2*c*c
        # Orthogonal projection onto the two base vertices. The normal
        # complement has metric sign s. Its side is opposite sign[i].
        if s==1:
            h=1-(1-u)/(2*(1-c))
            scale=F(1)
            assert 1+u-2*h==2*c*(1-h)
        else:
            # Work with each future-sheet apex divided by its base product.
            scale=(1+u-2*c*c)/(2*(1-c*c))
            assert scale>1 and (scale-u)==(2*c*c-1)*(scale-1)
            h=F(1)
        t=(sum(pqr)-u)*h/(1+u)
        w=1/scale-2*h*h/(1+u)
        assert s*w>0
        off=root(w*D/(1-u*u))
        col=[h]*3
        col[i]=t-s*sign[i]*off
        a=solve(G,col)
        assert a[i]*sign[i]<0 and dot(a,col)*scale==1
        assert [dot(row,a) for row in G]==col
        proj.append(col)
        coordinates.append(a)
        scales.append(scale)
    H=[[dot(a,b)*root(scales[i]*scales[j]) for j,b in enumerate(proj)] for i,a in enumerate(coordinates)]
    assert H==list(map(list,zip(*H)))
    assert det(H)==D*det(coordinates)**2*scales[0]*scales[1]*scales[2]
    return [H[i][(i+1)%3] for i in range(3)],det(H)

rows=[
 (1,"2/3","1/45","1/45","113/135",-1,"-7/15"),
 (1,"2/3","1/45","1/45","-1/54",-1,"-7/15"),
 (1,"2/3","0","0","1/3",-1,"-1/2"),
 (1,"1/2","-23/50","-17/50","-7/50",1,"47/50"),
 (1,"1/2","-1/3","-1/3","-1/3",1,"1"),
 (1,"1/5","-37/75","-37/75","-37/75",-1,"1"),
 (1,"1/5","-3/5","-3/5","9/25",1,"0"),
 (-1,"2/3","14/9","14/9","77/27",1,"2"),
 (-1,"2/3","8/3","8/3","11",-1,"2"),
 (-1,"1/2","2","2","2",-1,"1"),
 (-1,"1/2","2","2","2",1,"47/27")]
for s,c,p,q,r,e,v in rows:
    sides=list(map(F,[p,q,r]))
    u=F(v)
    for i in range(3):
        rotated=sides[i:]+sides[:i]
        a,d=image(s,F(c),rotated,[e]*3)
        assert a==[u]*3 and d==(1-u)**2*(1+2*u)
        assert (d==0)==(u in (1,F(-1,2)))
        if len(set(sides))>1:
            b,_=image(s,F(c),rotated,[-e]*3)
            assert len(set(b))>1
    mixed,_=image(s,F(c),sides,[-e,e,e])
    if u==0: assert mixed==[0,0,0]
    print('sphere' if s==1 else 'hyperbolic', c,p,q,r,'sign',e,'product',v,'output determinant',d)
print('All',len(rows)*3,'cyclic cases passed, including coincidence and great-circle boundaries.')
