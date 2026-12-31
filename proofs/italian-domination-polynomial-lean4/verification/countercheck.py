"""No atlas or previous solver's routines. Plain Python. Label tests by open sums."""
from itertools import combinations,product
from collections import Counter,defaultdict
from math import comb
from functools import lru_cache
import sys
def graph(n,E):
    A=[0]*n
    for i,j in E:
        assert i!=j and A[i]>>j&1==0
        A[i]|=1<<j;A[j]|=1<<i
    return tuple(A)
def inv(A):
    return tuple(((1<<len(A))-1)^m^(1<<i) for i,m in enumerate(A))
def pop(x):return bin(x).count('1')
def members(m):return [i for i in range(m.bit_length()) if m>>i&1]
def literal(A):
    adj=[members(r) for r in A];n=len(A);I=[0]*(2*n+1)
    for f in product((0,1,2),repeat=n):
        for i,a in enumerate(f):
            if a==0 and sum(f[j] for j in adj[i])<2:break
        else:I[sum(f)]+=1
    return tuple(I)
def census(A):
    Z=Counter()
    for S in range(1<<len(A)):
        M=0
        for v,r in enumerate(A):
            if S>>v&1:continue
            h=S&r
            if not h:break
            if not h&(h-1):M|=h
        else:Z[pop(S^M),pop(M)]+=1
    return Z
def expansion(F,n):
    res=[0]*(2*n+1)
    for (a,b),m in F.items():
        for t in range(a+1):res[a+2*b+t]+=m*comb(a,t)
    return tuple(res)
def moves(F):
    T=F.copy();quotient=Counter()
    for a in range(max([0]+[u for u,b in T]),1,-1):
        for u,b in list(T):
            if a!=u:continue
            k=T.pop((a,b));quotient[a-2,b]+=k
            T[a-1,b+1]+=2*k;T[a-2,b+2]-=k;T[a-2,b+1]+=k
    return tuple(sorted((u,b,m) for (u,b),m in T.items() if m)),{x:y for x,y in quotient.items() if y}
def witness():
    for name,seq in zip('ABCD',[
        '04 15 25 06 36 56 17 27 37 08 18 48 68 78',
        '04 15 25 06 16 36 17 37 47 08 28 58 68 78',
        '04 14 05 25 35 16 26 36 07 27 37 47 08 18 28 48 58',
        '03 04 14 15 25 06 26 46 27 37 47 57 08 18 28 38 68']):
        A=graph(9,[tuple(map(int,e)) for e in seq.split()])
        print(name,'rows',A)
        Z=census(A);I=literal(A);assert I==expansion(Z,9)
        O=tuple(sum(m for (a,b),m in Z.items() if a+b==k) for k in range(10))
        print('I',I,'\nD',O,'\nF',sorted(Z.items()))
        print('dominating pairs',[(i,j) for i,j in combinations(range(9),2) if (1<<i)|(1<<j)|A[i]|A[j]==511])
        if name in 'AC':left=Z;di=I;do=O
        else:
            left.subtract(Z)
            rr,Q=moves(left)
            delta=tuple(a-b for a,b in zip(do,O))
            print('Delta',sorted((k,v) for k,v in left.items() if v),'Q',Q,'D difference',delta)
            assert not rr and di==I
            if name=='B':assert Q=={(2,0):1,(0,1):1} and delta==(0,0,-1,-1,0,0,0,0,0,0)
            else:assert Q=={(2,0):-2,(1,1):4,(0,2):-2} and not any(delta)
def small():
    for n in range(6):
        pairs=list(combinations(range(n),2));nvalid=0
        it={};red={}
        top=Counter(sum(f) for f in product(range(3),repeat=n))
        for mask in range(1<<len(pairs)):
            G=graph(n,[pairs[j] for j in members(mask)])
            I=literal(G);F=census(G);r,_=moves(F)
            assert I==expansion(F,n)
            assert it.setdefault(I,r)==r and red.setdefault(r,I)==I
            dense=max([0]+list(map(pop,inv(G))))<=2
            assert dense==((I[6] if n>=3 else 0)==top[6])
            if dense:nvalid+=1
        print('all labelled',n,len(it),'Italian classes',1<<len(pairs),'graphs',nvalid,'dense')
def components(n,lo=(1,0)):
    if not n:yield ()
    for j in range(lo[0],n+1):
        for c in range(1+(j>=3)):
            if (j,c)<lo:continue
            for rest in components(n-j,(j,c)):yield ((j,c),)+rest
def make(parts):
    E=[];base=0
    for j,c in parts:
        E.extend((i,i+1) for i in range(base,base+j-1))
        if c:E.append((base,base+j-1))
        base+=j
    return graph(base,E)
def signature(A,parts):
    cnt=Counter(parts)
    # Distance two measured by actual common neighbours, avoiding shorter paths.
    w=sum(sum(i!=j and not(m>>j&1) and bool(m&b) for j,b in enumerate(A))==2
          for i,m in enumerate(A))
    assert w==sum(j if c and j>=5 else max(0,j-4) for j,c in parts)
    return cnt[1,0],cnt[2,0],sum(pop(x)==2 for x in A),cnt[4,1],cnt[6,1],w
def dense_table(n,sig):
    if n<=1:return Counter({(n,0):1})
    a,b,s,q,r,w=sig
    m=s-2*q;p=comb(a,2)+b;h=a*(n-a)+n-a-s-2*b;t=(n-3)*m+2*q
    # Invert factorial moments of the number of links.
    tr=[comb(n,3)-t+w-2*r,t-2*w+6*r,w-6*r,2*r]
    f=Counter({(0,1):a,(2,0):p,(1,1):h,(0,2):comb(n,2)-m-p-h})
    f.update({(3-j,j):c for j,c in enumerate(tr)})
    f.update({(i,0):comb(n,i) for i in range(4,n+1)})
    assert min(f.values())>=0
    return +f
def recover(n,I):
    C=lambda j:comb(n,j)
    T=3*C(3)+4*C(4)+C(5)-I[5]
    m,q2=divmod(T,n-3);s=m+q2
    w=I[4]-C(2)+m-3*C(3)+2*T-C(4)
    u=I[3]-n+s-C(3)+T-w;a=-((-u)//(n-2));r2=a*(n-2)-u
    assert q2%2==r2%2==0
    return a,I[2]-a-C2(a),s,q2//2,r2//2,w
def C2(a):return comb(a,2)
def dense():
    omit={};days=0
    for n in range(12):
        both={};back={};bags=[{} for _ in range(6)];ncomp=0
        for parts in components(n):
            A=make(parts);G=inv(A);sig=signature(A,parts);F=census(G)
            assert F==dense_table(n,sig),(n,sig,F,dense_table(n,sig))
            I=expansion(F,n)
            if n<=9:assert I==literal(G);days+=3**n
            if n>=6:assert recover(n,I)==sig
            assert both.setdefault(sig,I)==I and back.setdefault(I,sig)==sig
            ncomp+=1
            if n<6:print('low',n,''.join(('C' if c else 'P')+str(j) for j,c in parts),sig,I[2:6]+(0,)*max(0,4-len(I[2:6])))
            if n>=7:
                for j in range(6):
                    sm=sig[:j]+sig[j+1:]
                    z,rest=bags[j].setdefault(sm,(I,parts))
                    if z!=I:omit.setdefault(j,(n,rest,parts))
        print('dense',n,'types',ncomp,'Italian classes',len(back))
    print('literal ternary label tests, component families',days)
    for k in range(6):print('necessary coordinate',k+1,*omit[k])
if __name__=='__main__':
    witness();small();dense()
