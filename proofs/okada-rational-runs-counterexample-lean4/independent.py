"""Independent test. Split at the actual north edges of the outside root,
use dense integer coefficient vectors, and certify the determinant by an
integer lower-triangular left multiplier. No divided-difference DP table.
"""
import json
from math import comb,gcd,prod
from pathlib import Path
def plus(out,p,q,f=1):
    if not p or not q:return
    out.extend([0]*max(0,len(p)+len(q)-1-len(out)))
    for i,a in enumerate(p):
        if a:
            a*=f
            for j,b in enumerate(q):
                out[i+j]+=a*b
def north(p,m):
    return [sum(comb(m,k)*p[i+k] for k in range(min(m+1,len(p)-i))) for i in range(len(p))]
def moments(N):
    m=3
    # E if k = 0,2 mod 5, by floor(3i/2)-floor(3(i-1)/2).
    W='ENENN'
    limit=N*5
    S={(a,0):[1] for a in range(5)}
    F={(a,0,0):[1] for a in (1,3)}
    C={}
    for h in range(1,limit+1):
        for a in (1,3):
            if W[(a+h-1)%5]!='N':continue
            for g in range(1,4):
                if h<g:continue
                v=[]
                for i in range(g-1,h):
                    plus(v,F.get((a,g-1,i)),S.get(((a+i)%5,h-1-i)))
                if v:F[a,g,h]=north(v,m)
        for a in (0,2):
            if h==1:continue
            v=[]
            for g in range(1,4):
                plus(v,F.get((a+1,g,h-1)),[comb(m,g)])
            if v:C[a,h]=v
        for a in (0,2):
            v=[]
            # The first atom is a zero-grade horizontal edge or a whole child.
            plus(v,[1],S.get((a+1,h-1)))
            for i in range(2,h+1):
                plus(v,C.get((a,i)),S.get(((a+i)%5,h-i)))
            if v:S[a,h]=[0]+v
    return [C[0,5*i][0] for i in range(1,N+1)]

def triangular(a):
    n=len(a)//2
    H=[[a[i+j+1] for j in range(n)] for i in range(n)]
    L=[];U=[]
    for r in range(n):
        v=[int(i==r) for i in range(n)]
        u=H[r][:]
        for i in range(r):
            b=U[i][i];c=u[i]
            v=[b*x-c*y for x,y in zip(v,L[i])]
            u=[b*x-c*y for x,y in zip(u,U[i])]
            g=gcd(*v)
            assert all(x%g==0 for x in u)
            v=[x//g for x in v];u=[x//g for x in u]
        assert v[r]>0 and all(x==0 for x in v[r+1:])
        assert all(x==0 for x in u[:r])
        L.append(v);U.append(u)
    assert [[sum(x*y for x,y in zip(row,col)) for col in zip(*H)] for row in L]==U
    assert all(U[i][i]>0 for i in range(n-1)) and U[-1][-1]<0
    det,rem=divmod(prod(U[i][i] for i in range(n)),prod(L[i][i] for i in range(n)))
    assert not rem
    print('L diagonal digits', [len(str(row[i])) for i,row in enumerate(L)])
    print('U diagonal signs',[1 if row[i]>0 else -1 for i,row in enumerate(U)])
    print('determinant',det)
    return L,det

if __name__=='__main__':
    a=moments(34)
    print('independently determined moments',a)
    L,d=triangular(a)
    assert a==json.loads(Path('moments40.json').read_text())[:34]
    assert str(d)==Path('signs40.log').read_text().splitlines()[-1]
    Path('cert.json').write_text(json.dumps(dict(moments=a,L=[v[:i+1] for i,v in enumerate(L)],det=d),indent=1)+'\n')
    print('both methods agree')

