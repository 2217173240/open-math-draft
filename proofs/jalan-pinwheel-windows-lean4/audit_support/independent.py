"""Exact checks. Python 3.9+. Run boxes.cpp first. Does not import solver code."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations_with_replacement as multisets,product
from math import comb
import ast,base64,json,re,zlib

if not __debug__: raise RuntimeError("Assertions are required")
here=Path(__file__).resolve().parent
source=here.parent
def mass(a,L=1):
    return sum((Q(1,(p-1)*L+1) for p in a),Q())
def slope(a):
    return sum((Q(2*(3-p),p*p) for p in a),Q())
def F(k):return tuple(2**j+1 for j in range(k))
def bench(n):
    # Reconstruct by inverse compression, independent of the submitted bit test.
    if n<4:return [None,(),(2,),(3,3)][n]
    return (2,)+tuple(2*p-1 for p in bench(n//2))
def direct(n):
    k=0
    while 2**(k+1)<=n:k+=1
    return F(k) if 2*n<3*2**k else F(k-1)+(2**k+1,)*2
def best(n,L):
    if L==1:
        if n==6:return (3,3,4)
        if n==7:return (3,5,5,5)
        if 12<=n<=15:return (3,3,4,7)
    return direct(n)
# Independent tiny search. Every partition of slots into unlabeled, nonempty
# blocks represents all words up to injective reassignment of letters. A singleton
# or unused label has unbounded separation. Match by sorting (exchange argument).
infty=10**9
coll={}
def generate(n):
    profiles=set()
    def visit(t,blocks):
        if t==n:
            v=tuple(sorted(min([y-x for x,y in zip(b,b[1:])]+[infty]) for b in blocks))
            profiles.add(v)
            return 1
        count=visit(t+1,blocks+[(t,)])
        for j,b in enumerate(blocks):
            count+=visit(t+1,blocks[:j]+[b+(t,)]+blocks[j+1:])
        return count
    num=visit(0,[])
    for k in range(n):
        antichain=[]
        for v in sorted([u+(infty,)*(k-len(u)) for u in profiles if len(u)<=k],reverse=True):
            if all(any(x>y for x,y in zip(v,w)) for w in antichain):
                antichain.append(v)
        coll[n,k]=antichain
    return num
def fits(n,a):
    assert tuple(sorted(a))==a and all(1<=p<infty for p in a)
    if len(a)>=n:return True
    return any(all(p<=g for p,g in zip(a,v)) for v in coll[n,len(a)])
def wordcheck(n,a):
    for w in product(range(len(a)),repeat=n):
        if all(w[t]!=w[u] or u-t>=a[w[t]] for u in range(n) for t in range(u)):
            return True
    return False
bell=[1,1,2,5,15,52,203,877,4140,21147,115975]
for n,x in enumerate(bell):assert generate(n)==x
tiny=tuples=compressed=doubled=failures=0
for n in range(7):
    for k in range(4):
        for a in product([1,2,3,4,5,12],repeat=k):
            assert wordcheck(n,a)==fits(n,tuple(sorted(a)))
            tiny+=1
for n in range(1,11):
    optimum={L:Q() for L in (1,2,3,5,37)}
    for k in range(n):
        for a in multisets(range(1,n+1),k):
            tuples+=1
            ok=fits(n,a)
            # Lift all capped N's, keeping singleton and unused letters available.
            assert fits(n,tuple(101 if x==n else x for x in a))==ok
            if 2 in a:
                p=a.index(2)
                b=tuple((x+1)//2 for x in a[:p]+a[p+1:])
                assert fits(n//2,b)==ok
                compressed+=1
            if not ok:
                failures+=1
                assert 1 not in a
                if n<=5:
                    assert not fits(2*n,a+(n+1,))
                    doubled+=1
                for L in optimum:optimum[L]=max(optimum[L],mass(a,L))
    assert all(optimum[L]==mass(best(n,L),L) for L in optimum)
    print("partition maximum",n,*(str(x) for x in optimum.values()))
assert fits(0,()) and not fits(1,()) and fits(1,(999,))
assert fits(2,(3,3)) and not fits(2,(3,))
assert fits(5,(2,2)) and fits(5,(1,99)) and not fits(5,(3,4,4))
assert fits(3,(2,7)) and not fits(3,(3,7))
# Incorrectly use ceil(N/2) in compression: (2) actually covers one.
assert fits(1,(2,)) and not fits(1,())
# Incorrectly require a cyclic word: a single period 2 cannot repeat at distance 1.
print("partitions",sum(bell),"word cross-checks",tiny,"sorted tuples",tuples,
      "failures",failures,"compression",compressed,"doubling",doubled)
# Compare every independent box leaf with both original implementations and the paper.
ties,excess=[],[]
sums=[0]*8
for line in (here/'boxes.log').read_text().splitlines():
    tag,*d=line.split()
    n,*a=map(int,d)
    if tag=='summary':
        count,dl,dv,wl,wv,el,ev,states=a
        assert count==comb(2*n-2,n-1)==dv+wv+ev and el==ev
        sums=[x+y for x,y in zip(sums,a)]
    else:
        assert tag in ['tie','excess']
        a=tuple(a)
        if tag=='tie':
            assert mass(a)==mass(bench(n))
            ties.append((n,a))
        else:
            assert mass(a)>mass(bench(n)) and min(a)>=3
            excess.append((n,a))
        if n<=10: assert not fits(n,a)
print("box totals excluding N=1 (volume, low boxes and volume, covered boxes and volume, exact boxes and volume, DP states)",*sums)
print("extra ties",[(n,a) for n,a in ties if a!=bench(n)])
py=[];cpp=[];paper=[]
for line in (source/'verification/numerical.log').read_text().splitlines():
    if re.match(r'^\s*\d+ ',line):
        n,vis,tests,val,lists=line.split(maxsplit=4)
        py.extend((int(n),x) for x in ast.literal_eval(lists))
        assert Q(val)==mass(best(int(n),1))
for line in (source/'residues.log').read_text().splitlines():
    if line.startswith("candidate "):
        _,n,*a=line.split()
        cpp.append((int(n),tuple(map(int,a))))
for line in (here/'short.log').read_text().splitlines():
    n,a=line.split(maxsplit=1)
    paper.append((int(n),ast.literal_eval(a)))
assert len(excess)==9 and excess==py==cpp==paper
print("nine strict excesses",excess)
# Clear the denominators in W_{X+2}(T)-W_{X+2}(A) directly.
def numerator(t,a):
    coeff=Counter(t);coeff.subtract(a)
    coeff={p:c for p,c in coeff.items() if c}
    total=[0]*len(coeff)
    for p,c in coeff.items():
        v=[c]
        for q in coeff:
            if q==p: continue
            v=[(2*q-1)*x+(q-1)*y for x,y in zip(v+[0],[0]+v)]
        total=[x+y for x,y in zip(total,v)]
    return total
for n,a in excess:
    c=numerator(bench(n),a)
    assert c[0]>0 and min(c)>=0
    print("coefficient check",n,a,c)
    if a!=(3,5,5,5):assert 3*mass(a)<3*mass(bench(n))+slope(bench(n))/3
    else:assert c==[3,6,2]
for n in range(1,32):
    assert (n,bench(n)) in ties and slope(bench(n))>=0
    z=[a for m,a in ties+excess if n==m]
    assert max(map(mass,z))==mass(best(n,1)) and best(n,1) in z
assert slope(bench(6))==Q(9,50) and slope(bench(12))==Q(11,54)
assert mass((3,5,5,5,8))==Q(127,120)
assert mass(F(5))+Q(1,32)==Q(30221,24480)
for k,m,j in [(5,63,8),(6,127,1),(7,1,0)]:
    margin=mass(F(k))+mass(F(j),m)-Q(30221,24480)
    print("k, gap and slope",k,margin,slope(F(k)))
    assert slope(F(k))>0 and margin>0
    if k==5:assert margin>Q(1,25000)
    if k==7:assert margin==Q(991,68640)
# All adjacent dyadic and 3:2 breakpoints, and very large integer scales.
boundary={1,2,3,31,32,33,10**6,10**55}
for k in list(range(2,17))+[70,150]:
    for m in [2**k,3*2**(k-1)]:boundary.update([m-1,m,m+1])
for n in sorted(boundary):
    assert direct(n)==bench(n)
    h=0
    while n//2**h>=32:h+=1
    m=n//2**h
    assert 1<=m<32 and (not h or m>=16)
    for L in (1,2,3,17,2**36+1):
        assert mass(best(n,L),L)==mass(F(h),L)+mass(best(m,L*2**h),L*2**h)
        # Exact interval for Phi(L)-Phi(LN) at non-dyadic windows.
        # Sum j<q, add all the possible subtracted tail to the error.
        if n&(n-1) and n<2048:
            q=32
            assert mass(best(n,L),L)<mass(F(q),L)-mass(F(q),L*n)-Q(2,L*n*2**q)
print("boundaries",len(boundary),"million-agent-count",len(direct(10**6)))
# Inspect the TeX payload. Check every reservation across two complete cycles
# and count the exact size of every sorted leaf by dynamic programming.
tex=(source/'paper/windows.tex').read_text()
arr,trees=json.loads(zlib.decompress(base64.b64decode(tex.split("\n%BEGIN-DATA\n")[1].split("\n%END-DATA")[0])))
assert len(arr)==910 and len(trees)==17
for periods,p,masks in arr:
    assert 0<p and len(periods)==len(masks) and all(0<=m<2**p for m in masks)
    assert all(3<=q<=p for q in periods)
    used=[-p]*len(periods)
    for t in range(2*p):
        seen=False
        for i,b in enumerate(masks):
            if (b>>(t%p))&1:
                seen=True
                assert t-used[i]>=periods[i]
                used[i]=t
        assert seen
def cardinal(l,h):
    prev=[1]+[0]*18
    for x,y in zip(l,h):
        row=[0]*19
        cumulative=0
        for j in range(19):
            cumulative+=prev[j]
            if x<=j<=y:row[j]=cumulative
        prev=row
    return sum(prev)
def check(l,h):
    tag=next(it);tags[tag]+=1
    if tag==2:
        i,p=next(it),next(it)
        assert 0<=i<len(l)
        u=h[:];u[i]=min(u[i],p)
        for j in range(i-1,-1,-1):u[j]=min(u[j],u[j+1])
        b=l[:];b[i]=max(b[i],p+1)
        for j in range(i+1,len(l)):b[j]=max(b[j],b[j-1])
        return check(l,u)+check(b,h)
    count=cardinal(l,h)
    if tag==1:
        j=next(it)
        assert 0<=j<len(arr)
        a=arr[j][0]
        assert len(a)<=len(h) and all(a[t]>=h[t] for t in range(len(a)))
    else:
        assert tag==0
        assert mass([x-int(x>=10) for x in l])+Q(1,max(9,l[-1]-1))<Q(30221,24480)
    totals[tag]+=count
    return count
tags=Counter();totals=Counter()
for k,d in enumerate(trees,1):
    it=iter(d)
    assert check([3]*k,[18]*k)==comb(15+k,k)
    assert next(it,None) is None
assert tags=={0:10084,1:7639,2:17706} and sum(totals.values())==comb(33,17)-1
print("calendar counts",tags,"low and covered volumes",totals)
print("PASS")
