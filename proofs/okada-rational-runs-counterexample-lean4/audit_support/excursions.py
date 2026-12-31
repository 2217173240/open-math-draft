"""Independent Python 3.9+ reconstruction. No input files or external libraries.
The first north after each east allows elimination of all incomplete-root states.
Polynomials are dictionaries from NET balance (not surplus) to multiplicity.
The determinant uses traces and Newton identities, without elimination.
"""
from collections import Counter
from functools import lru_cache
from itertools import product,combinations
from math import comb,prod,gcd
from fractions import Fraction as Q
import json

def period(p,q):
    return ''.join('E'+'N'*(i*p//q-(i-1)*p//q) for i in range(1,q+1))
W=period(3,2)
assert W=='ENENN' and gcd(3,2)==1 and 2<3 and 2*3==3*2
color=[comb(3,i) for i in range(4)]
def source(w,v,variant='normal'):
    """Direct boundary and owner definition. Return a surplus or None.
    Indices of letters and owners are zero-based, boundaries are prefix lengths.
    No stack and no first-return assumption.
    """
    H=[0];B=[0];owned={}
    for i,(letter,k) in enumerate(zip(w,v)):
        if letter=='E':
            H.append(H[-1]+k);B.append(B[-1]+1)
        else:
            H.append(H[-1]-1);B.append(B[-1]-k)
            if min(H)<0:return
            cand=[t for t in range(i+1) if H[t]<=H[-1]]
            if variant=='strict':cand=[t for t in cand if H[t]<H[-1]]
            if not cand:return
            owner=min(cand) if variant=='first' else max(cand)
            if w[owner]!='E' or owner>=i:return
            owned.setdefault(owner,[]).append(i)
    roots={s:rs for s,rs in owned.items() if len(rs)==v[s]>0}
    if 0 not in roots or roots[0][-1]!=len(w)-1:return
    for s,rs in roots.items():
        if variant=='only_final':rs=rs[-1:]
        for r in rs:
            b=s if variant=='before_E' else s+1
            if variant!='no_balance' and B[r+1]<B[b]:return
    return B[-1]-1

def frames(w,v):
    """Forward frame machine, with tagged owners and baselines for invariants."""
    live=[];B=0;H=[0]
    for i,(x,k) in enumerate(zip(w,v)):
        if x=='E':
            B+=1;H.append(H[-1]+k)
            if k:live.append([i,k,0,B])
            elif live:live[-1][2]+=1
            else:return
        else:
            H.append(H[-1]-1);B-=k
            if not live:return
            s,j,d,b=live[-1]
            assert s==max(t for t in range(i+1) if H[t]<=H[-1])
            if d<k:return
            live[-1][1]-=1;live[-1][2]-=k
            if j==1:
                live.pop()
                if not live:
                    if i+1==len(w):return d-k
                    return
                live[-1][2]+=1+d-k
        assert sum(x[1] for x in live)==H[-1] and live[-1][2]==B-live[-1][3]

def literal():
    checks=0
    for w in ['']+[''.join(x) for n in range(1,6) for x in product('EN',repeat=n)]+[
            (W*3)[a:a+n] for n in range(6,9) for a in range(5)]:
        for v in product(range(4),repeat=len(w)):
            z=source(w,v)
            assert z==frames(w,v),(w,v,z,frames(w,v))
            checks+=1
    print('all grades, arbitrary directions through length 5 and all phases lengths 6..8:',checks)
    for a in range(5):
        w=W[a:]+W[:a]
        counts=Counter();grades=[]
        for v in product(range(4),repeat=5):
            mult=prod(color[k] for k in v)
            for var in ['normal','strict','first','before_E','only_final','no_balance']:
                z=source(w,v,var)
                if z==0:counts[var]+=mult
                if var=='normal' and z is not None:
                    counts['surplus_'+str(z)]+=mult
                    if z==0:grades.append((v,mult))
        print('rotation',a,w,dict(counts),'grade vectors',grades)
    for n in (2,3):
        w=W*n;ee=[i for i,x in enumerate(w) if x=='E']
        nn=[i for i,x in enumerate(w) if x=='N']
        # Restriction to the two necessary totals. E total follows from spanning.
        N=[v for v in product(range(4),repeat=len(nn)) if sum(v)==len(ee)-1]
        stats=Counter();trial=0
        for v in product(range(4),repeat=len(ee)):
            if sum(v)!=len(nn):continue
            z=[0]*len(w)
            for i,k in zip(ee,v):z[i]=k
            for u in N:
                trial+=1
                for i,k in zip(nn,u):z[i]=k
                ok=source(w,z)
                assert ok==frames(w,z)
                if ok==0:stats['uncolored']+=1;stats['colored']+=prod(color[k] for k in z)
                if n==2:
                    for var in ['before_E','first','only_final','no_balance','strict']:
                        if source(w,z,var)==0:stats[var]+=prod(color[k] for k in z)
        print('literal n',n,'trials',trial,dict(stats))
        assert stats['colored']==atom(0,5*n)[1]
def add(out,a,b,scale=1):
    for i,x in a.items():
        for j,y in b.items():
            out[i+j]=out.get(i+j,0)+scale*x*y
def north(p):
    # One owned N. We enumerate its labeled grades explicitly by color count.
    ret={}
    for i,mult in p.items():
        for k in range(min(3,i)+1):
            ret[i-k]=ret.get(i-k,0)+mult*color[k]
    return ret
@lru_cache(None)
def forest(a,h):
    # Unique cut at first return of H, including horizontal grade-zero singletons.
    if h==0:return {0:1}
    if W[a]!='E':return {}
    p={}
    for t in range(1,h+1):
        c=atom(a,t)
        if c:add(p,c,forest((a+t)%5,h-t))
    return p
@lru_cache(None)
def atom(a,h):
    # Positive first-return arch, or a singleton E of grade zero.
    if h==0 or W[a]!='E':return {}
    if h==1:return {1:1}
    if W[(a+h-1)%5]!='N':return {}
    # The first N occurs immediately. It sees zero funds. Grade 1 closes here.
    if h==2:return {1:color[1]}
    # Grade 2, just a forest between first and last N. Grade 3, exactly
    # one further owned N at offset r between them. Sum BEFORE paying the last N.
    b=(a+2)%5
    before={d:color[2]*m for d,m in forest(b,h-3).items()}
    for r in range(2,h-1):
        if W[(a+r)%5]!='N':continue
        left=forest(b,r-2)
        if left:add(before,north(left),forest((a+r+1)%5,h-r-2),color[3])
    return {d+1:m for d,m in north(before).items()}

def mm(A,B):
    cols=list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in A]
def char(A):
    # Coefficients of det(I-tA) in increasing degree order, 1,e1,...,en (signed).
    M=A;tr=[None];c=[1]
    for k in range(1,len(A)+1):
        tr.append(sum(row[i] for i,row in enumerate(M)))
        u,r=divmod(-sum(tr[j]*c[k-j] for j in range(1,k+1)),k)
        assert r==0
        c.append(u)
        if k<len(A):M=mm(M,A)
    return c
def det(A):return (-1)**len(A)*char(A)[-1]
def mat(a,rows,cols):return [[a[i+j] for j in cols] for i in rows]  # a[0]=a_1
def leads(a,s):
    return [1]+[det(mat(a,range(k),range(s,s+k))) for k in range(1,18)]
def adj_last(A):
    # Cayley-Hamilton: adj A = (-1)^(n-1) (A^(n-1)+c1 A^(n-2)+...+c_(n-1) I).
    v=[0]*len(A)
    for b in char(A)[:-1]:
        v=[sum(t*x for t,x in zip(row,v)) for row in A]
        v[-1]+=b
    return [(-1)**(len(A)-1)*x for x in v]
def sf(a):
    # Formal power series inversion, extracting every S-fraction coefficient.
    f=[Q(v,a[0]) for v in a]
    out=[]
    while len(f)>1:
        g=[Q(1)]
        for n in range(1,len(f)):
            g.append(-sum(g[n-j]*f[j] for j in range(1,n+1)))
        out.append(-g[1]);f=[v/g[1] for v in g[1:]]
    return out
def run():
    literal()
    a=[atom(0,5*n).get(1,0) for n in range(1,35)]
    assert a[:7]==[33,1712,141630,14591502,1711451612,218702781864,29702342619483]
    for i,x in enumerate(a):print('a',i+1,x)
    minors=[det(mat(a,r,s)) for k in range(1,5) for r in combinations(range(4),k)
            for s in combinations(range(4),k)]
    assert len(minors)==69 and min(minors)>0
    assert all(x*z>y*y for x,y,z in zip(a,a[1:],a[2:]))
    D,E=leads(a,0),leads(a,1)
    assert D[1:5]==[33,1742846,191757979454860,47100294219268047658261620]
    assert min(D+E[:-1])>0>E[17]
    print('all 69 positive; strict log convex n=2..33')
    print('D1..17',''.join('+' if x>0 else '-' for x in D[1:]))
    print('E1..17',''.join('+' if x>0 else '-' for x in E[1:]))
    A=mat(a,range(17),range(1,18))
    v=adj_last(A)
    u=[sum(x*y for x,y in zip(row,v)) for row in A]
    assert u==[0]*16+[E[17]] and v[-1]==E[16]
    q=sum(x*y for x,y in zip(u,v))
    assert q<0
    print('E17',E[17]);print('adjugate witness q=v^T A v',q)
    alphas=sf(a)
    assert alphas[::2]==[Q(E[k]*D[k-1],D[k]*E[k-1]) for k in range(1,18)]
    assert alphas[1::2]==[Q(D[k+1]*E[k-1],E[k]*D[k]) for k in range(1,17)]
    print('formal S1..33',''.join('+' if x>0 else '-' for x in alphas))
    print('cached atoms and forests',atom.cache_info(),forest.cache_info())
    for (_,f) in [('atom',atom),('forest',forest)]:
        for a0 in range(5):
            for h in range(171):
                assert sum(f(a0,h).values())<=8**h<2**1700
    with open('regenerated.json','w') as out:
        json.dump(dict(a=a,D=D,E=E,v=v,q=q,alphas=list(map(str,alphas))),out,indent=1)
if __name__=='__main__':run()
