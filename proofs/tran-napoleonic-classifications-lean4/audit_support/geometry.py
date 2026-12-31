"""Independent exact audit, Python 3 + SymPy 1.14. No solver imports.
Input is measured side data ONLY. The erection routines see points, c and a side.
All comparisons reduce to rational numbers and square roots; no float tolerance.
The proposed classifier is evaluated separately after the geometric construction.
"""
from sympy import Rational as Q, sqrt, expand, radsimp, sympify, Add, fraction, I, conjugate, re, im, Float, __version__
from math import isqrt
from itertools import product

def norm(x):
    x=expand(x)
    if any(fraction(a)[1].is_Rational is not True for a in Add.make_args(x)):
        x=expand(radsimp(x,max_terms=12))
    assert not x.has(Float)
    return x
def sign(x):
    x=norm(x)
    if x==0:return 0
    # SymPy's automatic simplification can leave unlike radicands differing
    # by a rational square. Merge their coefficients by exact square tests.
    groups={}
    for u in Add.make_args(x):
        coeff,d=u.as_coeff_Mul()
        r=expand(d*d)
        assert r.is_Rational and (d==1 or (d.is_Pow and d.exp==Q(1,2))),(x,d,r)
        for z in groups:
            ratio=r/z
            v=isqrt(ratio.p); w=isqrt(ratio.q)
            if v*v==ratio.p and w*w==ratio.q:
                groups[z]+=coeff*Q(v,w)
                break
        else:groups[r]=coeff
    if not any(groups.values()):return 0
    # Certified rational enclosures. Do not rely on a numerical sign oracle.
    for bits in (48,112,256,512):
        lo=hi=Q(0)
        for r,coeff in groups.items():
            floor=isqrt(int((r.p<<(bits*2))//r.q))
            l,h=coeff*Q(floor,1<<bits),coeff*Q(floor+1,1<<bits)
            lo+=min(l,h);hi+=max(l,h)
        if lo>0:return 1
        if hi<0:return -1
    raise ArithmeticError(x)
def sq(x):
    x=norm(x)
    assert x.is_Rational and x>=0,x
    return sqrt(x)
def is0(t):return sign(t)==0
def same(a,b):assert is0(a-b),(a,b,norm(a-b))
def vec(*a):return tuple(map(norm,a))
def add(x,y):return vec(*(a+b for a,b in zip(x,y)))
def sub(x,y):return vec(*(a-b for a,b in zip(x,y)))
def scale(a,x):return vec(*(a*b for b in x))
def dot(x,y):return norm(sum(a*b for a,b in zip(x,y)))
def length2(x):return dot(x,x)
def cross(x,y):return vec(*(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3)))
def det(x,y,z):return dot(x,cross(y,z))
def unit(x):return scale(1/sq(length2(x)),x)
def scalar(s,x,y):return norm(x[0]*y[0]+s*(x[1]*y[1]+x[2]*y[2]))
def abssq(z):return norm(z*conjugate(z))
def lift(s,z):
    n=abssq(z)
    return vec((1-s*n)/(1+s*n),2*re(z)/(1+s*n),2*im(z)/(1+s*n))
def input_points(s,pqr):
    # Plane circle intersection in a stereographic chart (s=1), or Poincare disk (s=-1).
    # Solve |b-c|^2 = s(1-p)(1+s|b|^2)(1+s|c|^2)/2.
    p,q,r=pqr
    B2=s*(1-r)/(1+r); C2=s*(1-q)/(1+q)
    b=sq(B2)
    d2=s*(1-p)*(1+s*B2)*(1+s*C2)/2
    u=norm((B2+C2-d2)/(2*b))
    v2=norm(C2-u*u)
    if v2<=0:return None
    c=norm(u+I*sq(v2))
    return (Q(0),b,c)
def circle(B,C,c):
    # Circle in the perpendicular bisector plane through the two possible new
    # vertices, centred at M, radius set by the straight-chord half angle.
    M=scale(Q(1,2),add(B,C))
    if length2(M)==0:return None
    B0=sub(B,M)
    height2=length2(B0)*(1+c)/(1-c)
    along=norm((1-height2-length2(M))/(2*length2(M))) # coefficient from M towards M
    normal2=norm(height2-along**2*length2(M))
    return M,B0,along,normal2
def chord(A,B,C,c,e):
    M,B0,along,r2=circle(B,C,c)
    assert r2>0
    # Find the inward direction geometrically by subtracting the two components of A
    # in the base plane, without an oriented cross product, determinant or phase.
    N=sub(sub(A,scale(dot(A,M)/length2(M),M)),scale(dot(A,B0)/length2(B0),B0))
    assert sign(dot(N,A))==1
    D=add(add(M,scale(along,M)),scale(-e*sq(r2),unit(N)))
    same(length2(D),1)
    U,V=sub(B,D),sub(C,D)
    assert sign(length2(U))>0
    same(length2(U),length2(V));same(dot(U,V),c*length2(V))
    assert sign(det(D,B,C))*sign(det(A,B,C))==-e
    # Independently locate the centre using the plane normal, select short radius.
    X=unit(cross(U,V))
    if sign(dot(X,B))<0:X=scale(-1,X)
    assert sign(dot(X,B))>0 and sign(det(X,B,C))==sign(det(D,B,C))
    same(dot(X,B),dot(X,C));same(dot(X,B),dot(X,D))
    B1=sub(B,scale(dot(B,X),X));C1=sub(C,scale(dot(C,X),X))
    same(dot(B1,C1),(2*c*c-1)*length2(B1))
    # The opposite centre for the reflected chord gives the obtuse-base alternative.
    return D,X
def move(B,z):
    # Disk automorphism sending B to 0. Conformal, orientation preserving.
    den=1-conjugate(B)*z
    return norm(norm((z-B)*conjugate(den))/abssq(den))
def diskdist(z,w):return norm(1+2*abssq(z-w)/((1-abssq(z))*(1-abssq(w))))
def hypo(A,B,C,c,e):
    # Let v=T_B(C). In these coordinates at a proposed apex w one must have
    # T_w(v)/T_w(0)=exp(+-2 i beta) from equality of lengths and the angle.
    # Rearranging, 2w=v((1+u)+i sign*cot(beta)*(1-u)), u=|w|^2.
    # Solve the resulting reciprocal quadratic independently and discard exterior root.
    v=move(B,C); a=move(B,A)
    orient=sign(im(conjugate(v)*a))
    assert orient!=0
    m=-e*orient
    h=c/sq(1-c*c); t2=abssq(v)
    assert 0<t2<1
    d=norm(t2*(1+h*h)); b=norm(2*t2*(1-h*h)-4)
    disc=sq(b*b-4*d*d)
    u=norm((-b-disc)/(2*d)); outside=norm((-b+disc)/(2*d))
    assert sign(u)>0 and sign(1-u)>0 and sign(outside-1)>0
    same(u*outside,1)
    w=norm(v*((1+u)+I*m*h*(1-u))/2)
    same(abssq(w),u)
    z=move(-B,w)
    assert sign(1-abssq(z))>0
    same(move(B,z),w)
    assert sign(im(conjugate(v)*move(B,z)))==m
    # Direct distance and intrinsic angle tests at the actual apex in the original disk.
    left,right=move(z,B),move(z,C)
    same(abssq(left),abssq(right)); assert sign(abssq(left))>0
    same(right,left*(2*c*c-1+I*m*2*c*sq(1-c*c)))
    same(diskdist(z,B),diskdist(z,C))
    # Independent cross-check in the submitted model, including sheet and tangent sign.
    X=lift(-1,z); P=lift(-1,B); Q0=lift(-1,C); div=scalar(-1,X,P)
    same(div,diskdist(z,B));same(scalar(-1,X,X),1)
    assert sign(X[0])>0 and sign(div-1)>0 and sign(scalar(-1,scale(-1,X),P))<0
    assert sign(det(X,P,Q0))==-e*sign(det(lift(-1,A),P,Q0))
    l=sub(P,scale(div,X));r=sub(Q0,scale(div,X))
    same(scalar(-1,X,l),0);same(scalar(-1,X,r),0)
    assert sign(scalar(-1,l,l))<0
    same(-scalar(-1,l,r),(2*c*c-1)*(-scalar(-1,l,l)))
    return z
def rotate(t,i):return t[i:]+t[:i]
def pairs(x,f):return tuple(norm(f(x[i],x[(i+1)%3])) for i in range(3))
def equal(x):return is0(x[0]-x[1]) and is0(x[1]-x[2])
def classifier(s,pqr,c,e):
    # Only the prediction. No value from this routine is used for any erection.
    xyz=tuple(sq((1+p)/(2*c*c)-1) for p in pqr)
    x,y,z=xyz
    E=x*y+y*z+z*x; H=x+y+z-x*y*z
    if equal(pqr):return 'diag',None
    a=s*c
    if is0(a*a*(x*x+y*y+z*z)+2*a**3*E-(1-a)**2*(1+2*a)) and sign(e*H)>0:
        if s==1:return 'principal',norm(c*(1-c+c*E)/(1-c))
        if c>Q(1,2):return 'hyper',c/(1-c)
    if s==1:
        for i in range(3):
            t,v,u=rotate(xyz,i)
            if t!=v:continue
            A=c*t;B=1-c;R=4*c**3
            L=R*(A*A-B*B)/(A*A+B*B);M=R*2*A*B/(A*A+B*B)
            if is0(1+sum(pqr)-L*(1-E)-M*H) and sign(e*(L*H-M*(1-E)))>0:
                return 'extra',norm((1+rotate(pqr,i)[0]-2*c)/(2*(1-c)))
    return 'none',None
cases=0
def one(label,s,c,pqr,want,flip=None,mirror=False,cycle=0):
    global cases
    c=Q(c);pqr=tuple(Q(i) for i in pqr)
    assert 0<c<1 and all(s*(1-p)>0 and 1+p>2*c*c for p in pqr)
    source=input_points(s,pqr)
    if mirror:source=tuple(map(conjugate,source))
    source=rotate(source,cycle); pqr=rotate(pqr,cycle)
    ABC=tuple(lift(s,z) for z in source)
    assert sign(det(*ABC))==(-1 if mirror else 1)
    assert rotate(pairs(ABC,lambda x,y:scalar(s,x,y)),1)==pqr
    bysign={};answers=[]
    for e in (1,-1):
        if s==1:
            out,centres=zip(*(chord(*rotate(ABC,i),c,e) for i in range(3)))
            centreval=pairs(centres,dot)
            values=pairs(out,dot)
        else:
            pts=tuple(hypo(*rotate(source,i),c,e) for i in range(3))
            values=pairs(pts,diskdist)
            out=tuple(lift(s,z) for z in pts)
            for a,b in zip(pairs(out,lambda x,y:scalar(s,x,y)),values):same(a,b)
        bysign[e]=out
        branch,size=classifier(s,pqr,c,e)
        assert equal(values)==(branch!='none'),(label,e,branch,values)
        if size is not None:same(values[0],size)
        if s==1 and not equal(pqr):
            assert (branch=='principal')==(equal(centreval) and sign(centreval[0])<0)
            if branch=='extra':
                assert not equal(centreval)
                repeated=next(x for x in pqr if pqr.count(x)==2)
                assert (repeated>3*c-2)==(not is0(det(*out)))
                assert (repeated==3*c-2)==is0(det(*out))
        if equal(values):
            v=values[0]
            coincidence=(out[0]==out[1]==out[2])
            assert coincidence==is0(v-1)
            if s==1:
                assert (sign(v+Q(1,2))>0 and sign(1-v)>0)==(not is0(det(*out)))
                assert coincidence==(equal(pqr) and 3*pqr[0]==8*c*c-4*c-1 and sign(4*c-1)==e)
                if is0(v+Q(1,2)):
                    assert len(set(out))==3 and add(add(*out[:2]),out[2])==(0,0,0)
            else:
                assert (sign(v-1)>0)==(not is0(det(*out)))
                assert coincidence==(equal(pqr) and c==Q(1,2) and e==-1)
        if e in want:
            if want[e] is None:assert not equal(values)
            else:
                assert equal(values)
                same(values[0],Q(want[e]))
        if label.endswith('pair-only') and e==-1:
            assert out[0]==out[1] and out[1]!=out[2] and is0(values[0]-1)
            print(label,'inward repeated pair',values)
        answers.append((e,branch,str(values[0]) if equal(values) else 'unequal'))
    # All eight sign patterns. Nonuniform ones are controls outside the question.
    patterns=[]
    for signs in product([1,-1],repeat=3):
        seq=tuple(bysign[ee][i] for i,ee in enumerate(signs))
        val=pairs(seq,lambda x,y:scalar(s,x,y))
        if equal(val):patterns.append(''.join('+' if x==1 else '-' for x in signs))
        if signs==(-1,1,1) and flip is not None:
            assert val==tuple(map(Q,flip)),(label,val)
    cases+=1
    print(label,c,pqr,'reflected' if mirror else 'positive',answers,'all equality patterns',patterns,flush=True)
def shape(c,s,l2,m):
    return tuple(2*c*c*(1+l2*i*i)-1 for i in m)
def boundaries():
    # B,C symmetric about the first axis. c=3/5, allowed m=cos(a/2)>c.
    c=Q(3,5)
    for m in (c-Q(1,10**6),c,c+Q(1,10**6)):
        B=vec(m,sq(1-m*m),0); C=vec(m,-sq(1-m*m),0)
        M,U,t,h=circle(B,C,c)
        assert sign(h)==sign(m-c)
        if h==0:
            D=add(M,scale(t,M))
            assert D==(-1,0,0) and det(D,B,C)==0
            same(dot(sub(B,D),sub(C,D)),c*length2(sub(B,D)))
        print('spherical side comparison: m, squared offset sign',m,sign(h))
    assert circle(vec(1,0,0),vec(-1,0,0),c) is None
    assert input_points(1,(-Q(1,2),)*3) is None
    assert input_points(-1,(Q(7),Q(2),Q(2))) is None
    assert input_points(-1,(Q(8),Q(2),Q(2))) is None
    assert input_points(1,(-Q(3,5),)*3) is None
    # Euclidean chord beta versus spherical angle at D are distinct.
    A,B,C=(vec(1,0,0),vec(0,1,0),vec(0,0,1))
    D,X=chord(A,B,C,Q(1,2),1)
    assert D!=X
    l=sub(B,scale(dot(D,B),D));r=sub(C,scale(dot(D,C),D))
    same(dot(l,r),0)
    # For a symmetric base angle at a sphere centre there is also an obtuse-base
    # solution with equal intrinsic angle and negative common product.
    _,Y=chord(A,B,C,Q(1,2),-1)
    U=scale(-1,Y)
    assert sign(dot(U,B))<0 and sign(det(U,B,C))==sign(det(X,B,C))
    l=sub(B,scale(dot(U,B),U));r=sub(C,scale(dot(U,C),U))
    same(dot(l,r),-Q(1,2)*length2(l))
    assert U!=X
    print('Rejected collinear and impossible data, antipodes, alternative chord and centre interpretations.')
if __name__=='__main__':
    print('SymPy',__version__)
    boundaries()
    one('sphere-scalene',1,'1/2',('-23/50','-17/50','-7/50'),{1:'47/50',-1:None},('341/1350','47/50','7/18'))
    one('sphere-inward-scalene',1,'1/5',shape(Q(1,5),1,Q(112,197),(2,3,4)),{1:None,-1:'185/197'},mirror=True,cycle=2)
    one('sphere-pair-only',1,'1/2',('1/2','1/2','-1/3'),{1:None,-1:None})
    one('Tran-4.8-2',1,'1/2',('-1/5','-1/5','7/10'),{1:'-1/5',-1:None})
    one('extra-mixed',1,'1/5',('-3/5','-3/5','9/25'),{1:0,-1:None},(0,0,0))
    for k,r in enumerate(('113/135','-1/54')):
        one('sharp-'+str(k),1,'2/3',('1/45','1/45',r),{1:None,-1:'-7/15'},mirror=k==1,cycle=k+1)
    one('double-root',1,'2/3',(0,0,'1/3'),{-1:'-1/2',1:None})
    one('diag-equator',1,'1/2',('1/3',)*3,{1:'-1/2'})
    for c in map(Q,['1/2','1/5','249/1000','251/1000']):
        one('spherical-collapse',1,c,((8*c*c-4*c-1)/3,)*3,{sign(4*c-1):1})
    one('sphere-generic',1,'1/3',('1/7','-1/8','1/5'),{1:None,-1:None})
    one('hyp-out',-1,'2/3',('14/9','14/9','77/27'),{1:2,-1:None},('38/23',2,'26/23'))
    one('hyp-in',-1,'2/3',('8/3','8/3',11),{-1:2,1:None})
    one('hyp-pair-only',-1,'2/3',('241/81','241/81','3289/729'),{1:None,-1:None})
    for sign0,l,m in ((1,Q(25,152),(3,4,5)),(-1,Q(5,8),(2,3,5))):
        one('hyp-scalene',-1,'2/3',shape(Q(2,3),-1,l,m),{sign0:2,-sign0:None},mirror=sign0==1,cycle=2)
    for c in (Q(499,1000),Q(1,2),Q(501,1000)):
        one('hyp-diag',-1,c,(2,)*3,{-1:1,1:'47/27'} if c==Q(1,2) else {})
        one('hyp-threshold',-1,c,('14/9','14/9','77/27'),{1:None,-1:None})
    c=Q(501,1000)
    one('hyp-near-cutoff',-1,c,shape(c,-1,(1+c)/(2*c**2),(1,1,2*c)),{1:c/(1-c),-1:None})
    one('hyp-long',-1,'1/2',(10**5,)*3,{-1:1})
    print('PASS. Inputs:',cases,'uniform tests:',cases*2,'total patterns:',8*cases)
