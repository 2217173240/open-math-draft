"""Exact check independent of sanity.py and of both certificate verifiers.
Run from any directory with python3 audit_support/independent.py (without -O).
The only external data used are the calendar words in the supplied TeX;
the supplied partition trees play no role in this check.
"""
from itertools import combinations_with_replacement as combs, product
from math import comb, gcd
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
import base64,zlib,json
if not __debug__:raise RuntimeError('Assertions required')
T=Q(30221,24480)
def F(k):return tuple((1<<i)+1 for i in range(k))
def D(a):return sum((Q(1,v) for v in a),Q())
def H(a):return sum((Q(1,v-int(v>9)) for v in a),Q())+Q(1,max(9,max(a,default=0)-1))
def cyc(a,w):
    # Check every forbidden forward distance, including across t=0.
    assert w and all(0<=i<len(a) for i in w)
    for t in range(-len(w),0):
        assert all(w[t]!=w[(t+j)%len(w)] for j in range(1,a[w[t]]))
def word_automaton(a):
    """Use literal legal words of length max(a)-1 as vertices, all labels distinct.
    Repeatedly delete vertices with no outgoing edge left. Survivors give a
    periodic orbit. Acyclic layers determine the maximum finite word length.
    Return (cycle, None) or (None, lifetime)."""
    if not a:return None,0
    assert min(a)>=1
    length=max(a)-1
    def next_letters(w):
        for i,v in enumerate(a):
            if all(w[len(w)-d]!=i for d in range(1,min(len(w)+1,v))):yield i
    words=[()]
    for h in range(length):
        words=[w+(i,) for w in words for i in next_letters(w)]
        if not words:return None,h
    graph={w:[(i,(w+(i,))[1:]) for i in next_letters(w)] for w in words}
    alive=set(words)
    rounds=0
    while alive:
        keep={w for w in alive if any(v in alive for i,v in graph[w])}
        if keep==alive:
            w=min(alive);seen={};labels=[]
            while w not in seen:
                seen[w]=len(labels)
                i,w=next(e for e in graph[w] if e[1] in alive)
                labels.append(i)
            cycle=tuple(labels[seen[w]:]);cyc(a,cycle)
            return cycle,None
        alive=keep;rounds+=1
    return None,length+rounds-1
def check_words():
    cases=set()
    for k in range(5):cases.update(product(range(1,8),repeat=k))
    cases.update(product(range(1,6),repeat=5))
    cases.update(combs(range(2,8),5))
    cases.update([F(4),(3,4,5,6,7),(2,3,5,8),(2,3,5,10),(2,3,4,9),(6,)*6,(7,)*6,(1,2,3,4,5,6)])
    totals=Counter();memo={};byk={};permuted={};time_max={}
    def solve(a):
        if a not in memo:memo[a]=word_automaton(a)
        return memo[a]
    for a in sorted(cases,key=lambda a:(len(a),a)):
        k=len(a);w,lifetime=solve(a);b=tuple(sorted(a));r=F(k)
        totals[k,'count']+=1
        assert permuted.setdefault(b,lifetime)==lifetime
        if not w:
            assert lifetime is not None and D(a)<=D(r)
            assert 1 not in a and a.count(2)<2
            totals[k,'fail']+=1
            if k not in byk or D(a)>byk[k][0]:byk[k]=D(a),b
            if k not in time_max or lifetime>time_max[k][0]:time_max[k]=lifetime,b
            if min(a,default=3)>=3:
                assert H(a)<T
            else:
                assert b[0]==2
                c=tuple((p//2)+(p%2) for p in b[1:])
                assert solve(c)[1]*2+1==lifetime
                assert all(D(c[:m])<=D(F(m)) for m in range(k))
                u=tuple(Q(1,p) for p in c);v=tuple(Q(1,p) for p in F(k-1))
                g=lambda x:x/(2-x)
                dif=sum(map(g,v))-sum(map(g,u))
                assert (D(F(k-1))-D(c))/2<=dif<=D(r)-D(b)
                totals[k,'compressed']+=1
        else:
            assert D(a)>=1
    assert solve(())[1]==0 and D(())==0
    assert solve((2,2))[0] and not solve((2,))[0]
    assert solve((3,3,3,7))[0] and not solve((3,7))[0]
    assert solve((1,7))[0] and solve((1,7))[0].count(1)==0
    assert solve((2,3,5,9))[1]==15 and solve((2,3,5,8))[0]
    assert solve((3,4,5,6,7))[1]==34 and D((3,4,5,6,7))<D(F(5))
    assert solve((2,3,5))[1]==7 and D((2,3,5))>1
    assert solve((2,3))[1]==3  # min gap fails, maximum-gap packing can alternate
    assert D((2,5,5))>D(F(2)) and solve((2,5,5))[1]==5 # two values, three labels
    for k in range(5):assert byk[k]==(D(F(k)),F(k))
    print('literal suffix graph: ordered lists 1..7 up to k=4, 1..5 at k=5, sorted k=5 from 2..7, named boundaries')
    print('k count failing compressed largest failing density and witness, maximum finite length and witness IN SAMPLE')
    for k in sorted(byk):print(k,totals[k,'count'],totals[k,'fail'],totals[k,'compressed'],*byk[k],*time_max[k])
    print('distinct inputs',len(cases),'including auxiliary compressions',len(memo),'failures',sum(totals[k,'fail'] for k in range(7)))
    print('empty, period-one constant, unused and repeated labels, strict cutoff, max-gap pitfall, type count, and 34-slot nonruler PASS')
def integer_tests():
    assert [T-D(F(k)) for k in range(4,7)]==[Q(49,544),Q(1,32),Q(1,1056)]
    assert D(F(7))-T==Q(991,68640)
    for k in range(1,65):
        if k<=3:assert Q(k,3)<D(F(k))
        else:assert T<D(F(k))+Q(1,max(9,2**(k-1)-1))
        if k>=2:assert D(F(k-1))+Q(1,2**(k-1))-D(F(k))==Q(1,(2**(k-1)+1)*2**(k-1))
        assert D(F(k))==Q(1,2)+sum(Q(1,2*p-1) for p in F(k-1))
    for k in range(17):
        # Longest ruler words: 1+v_2(t) in one-based indexing.
        word=[(t&-t).bit_length()-1 for t in range(1,1<<k)]
        assert len(word)==2**k-1
        for i,v in enumerate(F(k)):
            positions=[j for j,x in enumerate(word) if x==i]
            assert len(positions)==2**(k-1-i)
            assert all(y-x>=v for x,y in zip(positions,positions[1:]))
    count=0
    for v in list(range(19,150))+[2**128-1,2**128,2**128+1]:
        for u in (list(range(3,v+1)) if v<150 else [3,9,10,v//2-1,v//2,v//2+1,v-1,v]):
            c=min(u,-(-v//2))
            assert (u==c or 2*c>=v)
            # Include both possible peaks when the old second-largest is tied.
            for z in [(),(u,)]:
                after=(z+(c,)) if u>9 else z+(u,)
                assert H(after)>=H(z+(u,v))
                count+=1
        assert H(())>=H((v,))
    print('k=1..64 margins and shift; ruler words k=0..16; delete/merge tests',count,'plus singletons PASS')
def independent_cover():
    """Count the entire finite domain with a fresh DP on sorted prefixes.
    Each calendar is padded by *unrestricted* coordinates after its last label.
    At each actual prefix and trial next lower bound, a score-impossible tail is pruned,
    or a single verified word fits every tail, or else the next actual value is fixed.
    No cuts, leaf IDs, ceilings, or arithmetic are imported from the certificate trees.
    """
    tex=(Path(__file__).resolve().parent.parent/'paper/ruler.tex').read_text()
    raw=zlib.decompress(base64.b64decode(''.join(l[2:] for l in tex.splitlines() if l.startswith('%!')),validate=True))
    cards=json.loads(raw)[0]
    assert len(cards)==910
    for a,w in cards:
        assert min(a)>0
        cyc(a,w)
    scale=24480
    for p in range(3,18):scale=scale*p//gcd(p,scale)
    threshold=scale//24480*30221
    weight={p:scale//(p-(p>9)) for p in range(3,19)}
    corr={p:scale//max(9,p-1) for p in range(3,19)}
    assert all(Q(weight[p],scale)==H([p])-Q(corr[p],scale) for p in weight)
    slots=sum(len(w) for a,w in cards)
    print('calendar words, slots, exact scale',len(cards),slots,scale)
    print('k sorted-tuples score-pruned calendar-certified visited-prefixes')
    grand=0
    for n in range(1,18):
        # A bit for each independently verified fit candidate.
        caps=[a+[18]*(n-len(a)) for a,w in cards if len(a)<=n]
        fit=[{p:sum(1<<j for j,a in enumerate(caps) if a[i]>=p) for p in range(3,19)} for i in range(n)]
        unconstrained=[sum(1<<j for j,a in enumerate(caps) if all(v>=18 for v in a[i:])) for i in range(n+1)]
        visited=0
        def walk(i,minimum,score,mask):
            nonlocal visited
            visited+=1
            rem=n-i
            if score+rem*weight[minimum]+corr[minimum]<threshold:
                return comb(18-minimum+rem,rem),0
            if mask & unconstrained[i]:
                return 0,comb(18-minimum+rem,rem)
            assert rem,('no witness for high-score full tuple',n,minimum,score)
            a=b=0
            for x in range(minimum,19):
                if score+rem*weight[x]+corr[x]<threshold:
                    a+=comb(18-x+rem,rem)
                    break
                l,r=walk(i+1,x,score+weight[x],mask&fit[i][x]);a+=l;b+=r
            return a,b
        low,wins=walk(0,3,0,(1<<len(caps))-1)
        assert low+wins==comb(n+15,15)
        grand+=low+wins
        print(n,low+wins,low,wins,visited,flush=True)
    assert grand==comb(33,16)-1
    print('all nonempty sorted tuples covered',grand,'PASS')
if __name__=='__main__':
    check_words()
    integer_tests()
    independent_cover()
