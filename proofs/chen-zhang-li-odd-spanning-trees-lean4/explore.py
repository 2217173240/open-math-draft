from itertools import combinations as C,product
from functools import lru_cache
def graphs(n):
    es=list(C(range(n),2))
    # distinct unlabeled graphs using vertex deletion and degree order
    allg=[()]
    for m in range(1,n+1):
        new=[]; keys=set()
        from itertools import permutations
        for h in allg:
            for sm in range(1<<(m-1)):
                e=tuple(sorted(h+tuple((i,m-1) for i in range(m-1) if (sm>>i)&1)))
                a=masks(m,e);d=[bin(b).count("1") for b in a]
                if d[-1]>min(d):continue
                groups=[tuple(j for j in range(m) if d[j]==r) for r in sorted(set(d))]
                sig=(tuple(sorted(d)),)
                def canonical(p):
                    q=[0]*m
                    for i,x in enumerate(p):q[x]=i
                    return sum(1<<(min(q[x],q[y])*m+max(q[x],q[y])) for x,y in e)
                key=sig+(min(canonical(sum(xs,())) for xs in product(*(permutations(b) for b in groups))),)
                if key in keys:continue
                keys.add(key);new.append(e)
        allg=new
    return allg
def masks(n,es):
    a=[0]*n
    for x,y in es:a[x]|=1<<y;a[y]|=1<<x
    return a
def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m-=b
def cert(n,k,E,f):
    G=E+tuple((i,n+v) for i,v in enumerate(f))+tuple(C(range(n,n+k),2))
    a=masks(n+k,G)
    s={(1<<(n+k))-1}
    for l in range((n+k)//2-1):
        s={m^(1<<i)^(1<<j) for m in s for i,j in C(bits(m),2) if m&a[i]&a[j]}
    return {(x,y) for x,y in G if ((1<<x)|(1<<y)) not in s}
def w(n,a,mask):
    t=0
    while mask:
        b=(mask&-mask);mask^=b;odd=0
        while b:
            i=(b&-b).bit_length()-1;b^=1<<i;odd^=1
            z=a[i]&mask;mask^=z;b|=z
        t+=odd
    return t
def approx(n,k,E):
    b=masks(n,E);a=[sum(1<<j for j in range(n) if i!=j and x&b[j]) for i,x in enumerate(b)]
    m=(1<<n)-1
    W=w(n,a,m)
    cl=W>=(k-2 if k>2 else k)
    att={i for i in range(n) if w(n,a,m^(1<<i))>=k-1}
    deep={}
    for i,j in E:
        pairs=[(x,z) for x,y in [(i,j),(j,i)] for z in bits(b[y]&~(1<<x))]
        deep[i,j]=pairs
    bad={e for e,pairs in deep.items() if all(w(n,a,m^(1<<x)^(1<<z))>=k for x,z in pairs)}
    return cl,att,bad,deep,a
def colors(n,k,init=()):
    if len(init)==n:yield init;return
    for j in range(min(k,max(init,default=-1)+2)):yield from colors(n,k,init+(j,))
def outcome(n,k,E):
    cl,att,bad,deep,a=approx(n,k,E); at={};bh={};bc={}; b=masks(n,E)
    # test only outside edge cases for which simple positive certificates unavailable
    for f in colors(n,k):
        d=0
        for x in f:d^=1<<x
        d^=(1<<k)-1
        def blocked(S):return all(f[i]==f[j] for i,j in C(set(range(n))-set(S),2) if a[i]&(1<<j))
        ha=[i for i in att if not d and i not in at and blocked((i,))]
        hb=[e for e in bad if e not in bh and all(d==((1<<f[i])^(1<<f[j])) and blocked((i,j)) for i,j in deep[e])]
        if not ha and not hb:continue
        missing=cert(n,k,E,f)
        for i in ha:
            if (i,n+f[i]) in missing:at[i]=f
        for e in hb:
            if e in missing:bh[e]=f
    return cl,att,bad,at,bh
if __name__=='__main__':
    for n in range(2,7):
        k0=2+n%2
        gs=graphs(n)
        for k in range(k0,n+3,2):
            counts=[0]*6;counter=[]
            for E in gs:
                cl,att,bad,at,bh=outcome(n,k,E)
                if cl:continue
                counts[0]+=1;counts[1]+=bool(att-at.keys());counts[2]+=bool(bad-bh.keys())
                counts[3]+=bool((att or bad) and not (at or bh))
                counts[4]+=bool(at);counts[5]+=bool(bh)
                if (att or bad) and not (at or bh) and len(counter)<7:counter.append((E,att,bad))
            print(n,k,counts,counter,flush=True)
