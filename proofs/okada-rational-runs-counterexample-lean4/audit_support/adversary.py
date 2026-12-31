"""Independent literal tests and finite counts. Run under Python >= 3.9 with assertions enabled.
One-based sets, intervals and endpoint maxima for the source. The machine implements the
submitted consume/resume transitions separately. No imports from either submission.
"""
from collections import Counter, defaultdict
from itertools import product, accumulate
from math import comb, prod
from fractions import Fraction
from pathlib import Path
import json, hashlib, re

W=''.join('E'+'N'*(3*j//2 - 3*(j-1)//2) for j in (1,2))
assert W=='ENENN'
C=tuple(comb(3,i) for i in range(4))
def edges(w):return [j for j,x in enumerate(w,1) if x=='E'],[j for j,x in enumerate(w,1) if x=='N']
def owners(w,g,mode=''):
    """Return the node map, or None when the whole node or the map fails.
    g has a sentinel at zero. North grades are ignored. No first-return hypothesis.
    """
    E,N=edges(w)
    H=[0]+list(accumulate(g[i] if x=='E' else -1 for i,x in enumerate(w,1)))
    assigned=defaultdict(list)
    for r in N:
        if min(H[:r+1])<0:return
        ok=[k for k in range(r) if H[k]<=H[r]-(mode=='strict')]
        if not ok:return
        s=1+(min(ok) if mode=='earliest' else max(ok))
        if s not in E or s>=r:return
        assigned[s].append(r)
    nodes={s:rs for s,rs in assigned.items() if g[s]>0 and (len(rs)==g[s] or mode=='partial')}
    if mode!='no-span' and (1 not in nodes or max(nodes[1])!=len(w)):return
    return nodes
def source(w,v,mode=''):
    g=(0,)+tuple(v)
    nodes=owners(w,g,mode)
    if nodes is None:return
    E,N=edges(w)
    B=lambda j:sum(s<=j for s in E)-sum(g[r] for r in N if r<=j)
    for s,rs in nodes.items():
        for r in rs[-1:] if mode=='end-only' else rs:
            if B(r-(mode=='pre-N'))<B(s-(mode=='pre-E')):return
    return B(len(w))-1
def machine(w,v,mode=''):
    # Literal translation of the original untagged frame code, top at the right.
    stack=[]
    for i,(x,k) in enumerate(zip(w,v)):
        if x=='E' and k:stack.append((k,0))
        else:
            if not stack:return
            j,d=stack.pop()
            if x=='E':stack.append((j,d+1))
            else:
                if d<k and mode!='saturate':return
                stack.append((j-1,max(0,d-k)))
        if i+1==len(w):
            if len(stack)==1 and stack[0][0]==0:return stack[0][1]
            return
        if stack[-1][0]==0:
            _,e=stack.pop()
            if not stack:return
            j,d=stack.pop()
            stack.append((j,d+(0 if mode=='drop-child' else e)+(mode!='omit-east')))
def full():
    # Every direction and grade sequence through length 6, then all 4^10 assignments.
    for batch,words in [('arbitrary 0..6',(''.join(x) for n in range(7) for x in product('EN',repeat=n))),
                       ('two periods',[W*2])]:
        cnt=Counter();accepted=Counter()
        for w in words:
            for v in product(range(4),repeat=len(w)):
                z=source(w,v)
                assert z==machine(w,v),(w,v,z,machine(w,v))
                cnt[z]+=1
                if z is not None:accepted[z]+=prod(C[k] for k in v)
        print(batch,'trials',sum(cnt.values()),'grades by surplus (None rejects)',dict(cnt),'colored',dict(accepted))
        if batch=='two periods':assert cnt[0]==28 and accepted[0]==1712
    # Rebuild all distinct colors as subsets of 3 in increasing bit-mask order within a grade.
    cells=[(k,rank) for k in range(5) for rank in range(1,comb(3,k)+1)]
    assert len(cells)==8 and cells==[(0,1),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1)]
    colors=Counter()
    mixed=0
    for c in product(cells,repeat=5):
        v=tuple(x[0] for x in c)
        if source(W,v)==0:colors[v]+=1
        if (source(W,v)==0)!=(machine(W,v[::-1])==0):mixed+=1
    assert sum(colors.values())==33 and mixed>0
    print('32768 fully colored words',dict(colors),'classification changes on reversed grade order',mixed)
    for i in range(5):
        w=W[i:]+W[:i]
        z=sum(prod(C[g] for g in v) for v in product(range(4),repeat=5) if source(w,v)==0)
        print('phase',i,w,z)
        assert z==[33,0,3,0,0][i]
    for mode in ('earliest','strict','partial','no-span','pre-E','pre-N','end-only','ignore-surplus','saturate','omit-east','drop-child'):
        f=machine if mode in ('saturate','omit-east','drop-child') else source
        found=False
        for w in [W,'EEENN','EENENN','EEENNN','EEEENNN','EEENENNN','EEENENNNN','EENEENNN']:
            count=delta=0
            for v in product(range(4),repeat=len(w)):
                old=source(w,v)==0
                y=f(w,v,mode)
                new=y is not None if mode=='ignore-surplus' else y==0
                a=prod(C[k] for k in v)
                count+=a*new
                if old!=new:
                    if not found:example=(v,old,new)
                    found=True;delta+=a
            if found:
                print('mutant',mode,w,'colored zero count',count,'changed labels',delta,'example (v,correct,mutant)',example)
                break
        assert found,mode

def deep():
    # Exactly n grade-3 easts then n zero easts. Subsequent payments are made greedily.
    for n in range(1,35):
        w=W*n
        g=[0]*(len(w)+1)
        E,N=edges(w)
        for i in E[:n]:g[i]=3
        node=owners(w,g)
        assert node is not None
        prec={r:s for s,rs in node.items() for r in rs}
        for r in N:
            s=prec[r]
            g[r]=min(3,sum(1 for e in E if s<e<r)-sum(g[i] for i in N if s<i<r))
        v=g[1:]
        assert min(v)>=0 and source(w,v)==machine(w,v)==0
        depth=max(sum(s<=i<max(rs) for s,rs in node.items()) for i in range(len(w)))
        if n in (1,2,3,17,34):print('valid nested example n',n,'max depth',depth,'grades',''.join(map(str,v)))
        changes=0
        for i in range(len(v)):
            for k in range(4):
                if k==v[i]:continue
                alt=v.copy();alt[i]=k
                assert source(w,alt)==machine(w,alt) and machine(w,alt)!=0
                changes+=1
        assert changes==15*n
    print('all 34 period lengths, changed each coordinate to all 3 different grades',15*sum(range(1,35)))
    # Same total expenditures and heights. Move the first paid unit to the first N.
    j=next(j for j in N if g[j])
    g[j]-=1;g[N[0]]+=1
    assert sum(g[i] for i in N)==len(E)-1 and source(w,g[1:]) is None and machine(w,g[1:]) is None
    print('n=34 preserved both grade totals, overspent at N1, both reject')

def comps(n,total):
    if n==0:
        if total==0:yield ()
        return
    for k in range(max(0,total-3*(n-1)),min(total,3)+1):
        for tail in comps(n-1,total-k):yield (k,)+tail
def pop(x):return x.bit_count() if hasattr(int,'bit_count') else bin(x).count('1')
def rectangle(n):
    """Each bit indexes a north-grade composition. Test all possible east rows by intersections.
    No east-total filter, stack, recurrence, prefix-credit guard or radix packing.
    """
    w=W*n
    E,N=edges(w)
    north=list(comps(len(N),len(E)-1))
    constraints={};weights=defaultdict(int)
    for i,v in enumerate(north):weights[prod(C[k] for k in v)] |= 1<<i
    for s in E:
        for r in N:
            if s>=r:continue
            # B_r >= B_s iff the sum of north grades on (s,r] <= the number of easts on (s,r].
            i,j=w[:s].count('N'),w[:r].count('N')
            cap=w[s:r].count('E')
            constraints[s,r]=int(''.join('1' if sum(v[i:j])<=cap else '0' for v in reversed(north)),2)
    hist=Counter();shapes=0
    for e in product(range(4),repeat=len(E)):
        g=[0]*(len(w)+1)
        for s,k in zip(E,e):g[s]=k
        d=owners(w,g)
        if d is None:continue
        shapes+=1
        assert sum(e)==len(N) and sum(map(len,d.values()))==len(N)
        bits=(1<<len(north))-1
        for s,rs in d.items():
            for r in rs:bits &= constraints[s,r]
        for weight,mask in weights.items():
            hist[weight*prod(C[k] for k in e)]+=pop(bits & mask)
    total=sum(m*f for m,f in hist.items())
    print('interval sieve n',n,'east rows',4**len(E),'north columns',len(north),'spanning shapes',shapes,'accepted uncolored',sum(hist.values()),'colored',total)
    return total
def orthogonal(a,t):
    # Rational orthogonalization of 1,x,... under <x^i,x^j>=a[i+j+t].
    def pair(p,q):return sum(c*d*a[i+j+t] for i,c in enumerate(p) for j,d in enumerate(q) if c and d)
    basis=[];D=[1];signs=''
    for k in range(17):
        p=[0]*k+[1]
        for q,d in basis:
            ratio=Fraction(pair(p,q),d)
            for i,x in enumerate(q):p[i]-=x*ratio
        assert all(pair(p,q)==0 for q,_ in basis)
        d=pair(p,p)
        assert d!=0
        basis.append((p,d))
        x=d*D[-1]
        assert x.denominator==1
        D.append(int(x))
        signs+='+' if d>0 else '-'
    print('Gram pivots shift',t,signs)
    return D
def finish(small):
    bundle=Path(__file__).resolve().parent.parent
    # Only this comparison reads external numbers and transcripts.
    a=json.loads(Path('regenerated.json').read_text())['a']
    assert a[:4]==small
    d,e=(orthogonal(a,t) for t in range(2))
    prev=json.loads((bundle/'audit_support/reference-counts.txt').read_text())
    assert prev['D']==d and prev['E']==e and min(d+e[:-1])>0>e[-1]
    v=prev['v']
    assert [sum(c*a[i+j+1] for j,c in enumerate(v)) for i in range(17)]==[0]*16+[e[-1]]
    assert v[-1]==e[-2] and prev['q']==e[-1]*v[-1]<0
    cert=json.loads((bundle/'cert.json').read_text())
    lean=(bundle/'Solution_Full.lean').read_text()
    def constant(key):return json.JSONDecoder().raw_decode(lean.split('def '+key+' : ')[1].split(':= ',1)[1])[0]
    assert a==constant('wants')==cert['moments'] and len(a)==34
    L=constant('rows');assert L==cert['L']
    assert list(map(len,L))==list(range(1,18))
    for i,row in enumerate(L):
        assert row[-1]>0
        for j in range(17):
            y=sum(c*a[k+j+1] for k,c in enumerate(row))
            if j<i:assert y==0
            if j==i:assert y*e[i]==row[-1]*e[i+1]
    text=(bundle/'paper/okada.tex').read_text()
    code,bigint=re.findall(r'\\begin{verbatim}\n(.*?)\\end{verbatim}',text,re.S)
    assert code==(bundle/'paper/check.py').read_text()
    assert str(-e[-1])==''.join(bigint.split()) and cert['det']==e[-1]
    assert (bundle/'verification/paper-counts.log').read_text().strip()==str(a[:7])+' '+str(e[-1])
    print('Signed determinant',e[-1])
    print('Digits',len(str(-e[-1])),'SHA256 signed ASCII',hashlib.sha256(str(e[-1]).encode()).hexdigest())
    print('All 34 counts, both pivot families, triangular witness, negative vector, paper code and digits agree')
if __name__=='__main__':
    assert __debug__
    full()
    deep()
    finish([rectangle(i) for i in range(1,5)])
