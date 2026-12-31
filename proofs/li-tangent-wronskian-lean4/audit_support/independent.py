"""Independent check. Python 3.9+ standard library. Run without -O.
No solver imports, jet identities, Taylor convolution or Vandermonde reduction.
LHS A: direct Gaussian-weighted polynomial differentiation in z. Exact symbolic
Leibniz expansion by subsets, then large fixed-point checks by integer Bareiss.
LHS B: finite differences of actual CDF and tangent functions, and of the first
derivatives, evaluated separately to high precision with all Gaussian factors.
"""
from collections import defaultdict
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, prod
assert __debug__

def c(s):
    k=len(s)
    v=(-1)**((k-1)//2)*2**(k-1)*s[-1]
    for i,x in enumerate(s[:-1]):
        v *= x**3*(x*x-s[-1]**2)**2
        for y in s[:i]: v *= (x*x-y*y)**4
    return v

def clean(a):
    return {e:v for e,v in a.items() if v}
def diff(p,s):
    # D_z[p(z) phi(sz)] with the factor phi(sz) carried implicitly.
    out=defaultdict(int)
    for e,v in p.items():
        if e: out[e-1]+=e*v
        out[e+1]-=s*s*v
    return clean(out)
def columns(s,remove=-1,shift=0):
    # Use the exact fundamental theorem D_z Phi(sz) = s phi(sz).
    d=2*len(s)-1
    cols=[]
    for j,t in enumerate(list(s)*2):
        p={0:t} if j<len(s) else diff({1:1},t)
        for _ in range(shift): p=diff(p,t)
        a=[]
        for _ in range(d):
            a.append(clean(p))
            p=diff(p,t)
        cols.append(a)
    del cols[remove]
    return cols

def formal_det(cols):
    # For each chosen subset of columns, sum partial products with their
    # permutation signs. Polynomial coefficients are exact integers or Fractions.
    layer={0:{0:1}}
    for j in range(len(cols)):
        following=defaultdict(lambda:defaultdict(int))
        for used,p in layer.items():
            for i,col in enumerate(cols):
                if used>>i&1: continue
                sign=(-1)**bin(used>>(i+1)).count("1")
                target=following[used|(1<<i)]
                for a,u in p.items():
                    for b,v in col[j].items():
                        target[a+b]+=sign*u*v
        layer={h:clean(t) for h,t in following.items() if any(t.values())}
    return layer.get((1<<len(cols))-1,{})
def at(cols,z):
    mat=[[sum(v*z**e for e,v in p.items()) for p in col] for col in cols]
    sign=last=1
    for j in range(len(mat)-1):
        if not mat[j][j]:
            i=next((i for i in range(j+1,len(mat)) if mat[i][j]),None)
            if i is None:return 0
            mat[i],mat[j]=mat[j],mat[i]
            sign=-sign
        u=mat[j][j]
        for i in range(j+1,len(mat)):
            for h in range(j+1,len(mat)):
                num=u*mat[i][h]-mat[i][j]*mat[j][h]
                assert num%last==0
                mat[i][h]=num//last
        last=u
    return sign*mat[-1][-1]

def symbolic():
    choices=[tuple(range(1,k+1)) for k in range(1,8)]
    choices.extend([(0,),(F(1,5),F(1,4)),(F(1,2),F(17,16),F(37,21)),
                    (F(1,4),F(2,5),F(1,2),F(6,7),F(8,3)),(1,1),(0,2,3),
                    (1,2,0),(-1,1,2),(-2,4,5),(-2,-3,-1,-5),(1,4,1,6),
                    (1,3,5,5,9),(1,2,4,8,16,32)])
    choices.extend(permutations([1,2,3,4]))
    for s in choices:
        k=len(s)
        w=formal_det(columns(s))
        assert w == clean({(2*k-1)*(k-1):c(s)}),(s,w)
        if k<=3 or k>5:print("Q(z)",s,w)
    print("PASS complete coefficient lists",len(choices))
    points=0
    for k in (*range(1,14),16,20):
        s=tuple(range(1,k+1))
        cols=columns(s)
        for z in (-3,-1,0,1,2):
            got=at(cols,z)
            assert got==c(s)*z**((2*k-1)*(k-1))
            points+=1
            if z==1:
                digits=len(str(abs(got)))
                if k in [8,12]:assert digits=={8:140,12:412}[k]
                print("unit argument",k,"digits",digits,"sign",1 if got>0 else -1)
    print("PASS integer points",points)
    # The source calls the unsigned minor a cofactor. An extra algebraic cofactor
    # sign (-1)^(1+2K) would give -36 at K=2. Other non-equivalent conventions:
    s=(1,2)
    a=columns(s)
    controls={"source":formal_det(a),"interleaved":formal_det([a[0],a[2],a[1]]),
              "drop first tangent":formal_det(columns(s,-2)),
              "orders 2..4":formal_det(columns(s,shift=1)),
              "undifferentiated tangent multiplier":formal_det(a[:2]+[[{1:1},{0:1},{}]])}
    print("controls",controls)
    assert controls["source"]=={3:36}
    assert controls["interleaved"]=={3:-36}
    assert controls["drop first tangent"]=={3:-144}
    assert all(w!={3:36} for name,w in controls.items() if name!="source")
    # In K=3, normalizing the functions before differentiating collapses
    # the two tangent columns to equal derivatives of z, regardless of CDFs.
    e=[{0:1},{},{},{},{}]
    assert formal_det(columns((1,2,3))[:3]+[e,e])=={}

getcontext().prec=315
# Gauss-Legendre computation of pi.
a,b,t,p=D(1),1/D(2).sqrt(),D('0.25'),D(1)
for _ in range(10):
    q=(a+b)/2
    t-=p*(a-q)**2
    a,b,p=q,(a*b).sqrt(),2*p
PI=(a+b)**2/(4*t)
N=1/(2*PI).sqrt()
def density(x):return N*(-x*x/2).exp()
def cdf(x):
    # Integrate the Maclaurin series of the normalized Gaussian from 0 to x.
    t=val=x
    for j in range(1,1000):
        t*= -x*x/(2*j)
        val+=t/(2*j+1)
        if abs(t)<D('1e-310'):break
    else:raise ArithmeticError
    return D('0.5')+N*val

def difference(f,x,r):
    if not r:return f(x)
    h=D('1e-28')
    return sum((-1)**j*comb(r,j)*f(x+(r-2*j)*h) for j in range(r+1))/(2*h)**r
def decimal_det(cols):
    # Independent full permutation expansion, with columns evaluated at real z.
    n=len(cols)
    return sum((-1)**sum(v>w for v,w in combinations(pi,2))*
               prod(cols[j][i] for i,j in enumerate(pi))
               for pi in permutations(range(n)))
def actual():
    assert cdf(D(0))==D('0.5')
    assert abs(cdf(D(1))-D('0.8413447460685429485852325456320379224779129667266044'))<D('1e-51')
    count=0
    for scales in [('1',),('1','2'),('0.6','1.1','2.3'),('0.3','0.5','0.9','1.4')]:
        s=list(map(D,scales));k=len(s);d=2*k-1
        for z in map(D,['-0.75','0','0.4','1']):
            originals=[];derivatives=[];normalized=[];factors=[]
            for j,u in enumerate(s+s[:-1]):
                if j<k:
                    f=lambda x:cdf(u*x)
                    df=lambda x:u*density(u*x)
                else:
                    f=lambda x:x*density(u*x)
                    df=lambda x:(1-u*u*x*x)*density(u*x)
                a=[difference(f,z,r) for r in range(1,d+1)]
                b=[difference(df,z,r) for r in range(d)]
                assert max(abs(x-y) for x,y in zip(a,b))<D('1e-47')
                originals.append(a);derivatives.append(b)
                factors.append(density(u*z))
                normalized.append([x/factors[-1] for x in a])
            q=c(s)*(z**(d*(k-1)) if k>1 else 1)
            w=q*prod(factors)
            vals=[decimal_det(cols) for cols in (originals,derivatives,normalized)]
            errors=[abs(x-y)/(abs(y) if y else 1) for x,y in zip(vals,[w,w,q])]
            assert max(errors)<D('1e-42'),(s,z,errors)
            if k==2 and z==1:
                funcs=[lambda x:cdf(x),lambda x:cdf(2*x),lambda x:x*density(x)]
                prematrix=[[difference(lambda x:f(x)/density(v*x),z,r) for r in range(1,4)]
                           for f,v in zip(funcs,[1,2,1])]
                row0=[[difference(f,z,r)/density(v*z) for r in range(3)]
                      for f,v in zip(funcs,[1,2,1])]
                before=decimal_det(prematrix)
                shifted=decimal_det(row0)
                print("K=2 z=1 controls, normalize first %.9g start order zero %.9g"%(before,shifted))
                assert abs(before-q)>1 and abs(shifted-q)>1 and abs(-vals[2]-q)>1
            print("K",k,"z",z,"W=%.10g"%vals[1],"expected=%.10g"%w,"max err=%.3g"%max(errors))
            count+=1
    print("PASS actual W, deleted minor before normalization, and Q",count)
if __name__=="__main__":
    symbolic()
    actual()
