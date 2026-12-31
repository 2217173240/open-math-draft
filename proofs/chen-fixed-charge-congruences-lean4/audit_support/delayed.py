"""Supplementary check of ALL noncanonical classes in the bounded sample.
Independent second method via one-color triangular numbers and base-p digits.
Run python3 -B delayed.py after challenge.py. No solver data."""
from challenge import author,delta,shift,conv,P,Counter
from math import isqrt
from collections import defaultdict
from functools import lru_cache
cost=lambda z:z*(z-1)//2
@lru_cache(None)
def part(D):
    a=[1]+[0]*D
    for j in range(1,D+1):
        for n in range(j,D+1):a[n]+=a[n-j]
    return a
def digit_method(p,k,D):
    """Apply Frobenius to each base-p digit; accumulate triangular shells
    in signed x plus the independent unrestricted partitions."""
    digits=[];r=k;t=1
    while r:
        digits.extend([t]*(r%p));r//=p;t*=p
    a={(0,0):1};b=[1]+[0]*D
    for t in digits:
        costs=[(t*z,t*cost(z)) for z in range(-isqrt(2*D//t)-1,isqrt(2*D//t)+3) if t*cost(z)<=D]
        z=defaultdict(int)
        for (j,n),c in a.items():
            for l,m in costs:
                if m+n<=D:z[j+l,n+m]+=c
        a={r:v%p for r,v in z.items() if v%p}
        b=[sum(b[n-i*t]*part(D//t)[i] for i in range(n//t+1))%p for n in range(D+1)]
    return a,b
def small():
    c=Counter();maximal=[];trace=0
    for k in range(1,53):
        for p in P:
            if k%p not in P[p]:continue
            h=author(k,42)
            missing=[(j,d) for j in range(1+k//2) for d in range(p) if d!=delta(p,k,j)]
            for D in [42,94,330]:
                a,b=digit_method(p,k,D)
                f={}
                for j in set(j for j,d in missing):
                    poly=[a.get((j,n),0) for n in range(D+1)]
                    f[j]=[x%p for x in conv(poly,b)]
                    assert all(f[j][n]==h[n].get(k-2*j,0)%p for n in range(43))
                    trace+=43
                    assert not any(f[j][delta(p,k,j)::p])
                todo=[]
                for j,d in missing:
                    m=next((n for n in range(d,D+1,p) if f[j][n]),None)
                    if m is None:todo.append((j,d))
                    else:
                        c[D]+=1
                        maximal.append((m,k,p,j,d,m//p,f[j][m]))
                missing=todo
                if not missing:break
            assert not missing,(k,p,missing)
    print('Small sample digit-method comparisons',trace,'newly witnessed at each depth',dict(c),'total',sum(c.values()))
    print('Latest q-degree small sample (degree,k,p,j,delta,n,mod coefficient)',max(maximal))
def large():
    # F^(M+1) = F(x,q) F(x^M,q^M) mod p. A fixed j is the sum over integers r
    # with x-exponents (j-Mr,Mr). Base exponent E(r)=cost(j-Mr)+M cost(r).
    # E(r)-E(0) = M*r*((M+1)*r-2*j)/2. For 0<=2j<=M+1,
    # only r=0 and possibly r=1 at 2j=M+1 contribute through E(0)+M-1.
    # The q^M unit series also contributes only its constant term.
    for M in [121,1331]:
        k=M+1;p=11;cnt=0;mx=[];h=author(k,15)
        for j in range(k//2+1):
            e=cost(j);mult=1+(2*j==k)
            assert all((cost(j-M*r)+M*cost(r)-e)==M*r*((M+1)*r-2*j)//2 for r in range(-3,4))
            assert all(h[n].get(k-2*j,0)%p==(0 if n<e else mult*part(31)[n-e]%p) for n in range(16))
            for d in range(p):
                choice=next((l for l in range((d-e)%p,32,p) if part(31)[l]%p),None)
                if d==delta(p,k,j):assert choice is None
                else:
                    assert choice is not None and choice<M
                    cnt+=1
                    mx.append((e+choice,j,d,(e+choice)//p,mult*part(31)[choice]%p))
        print('Large sample',k,'p=11',cnt,'noncanonical witnesses; maximal (degree,j,delta,n,residue)',max(mx))
if __name__=='__main__':small();large()
