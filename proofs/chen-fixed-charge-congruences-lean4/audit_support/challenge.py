"""Exact independent adversarial tests. Python >=3.9, standard library only.
No input from the solver. Truncations check identities, never infer an infinite zero.
"""
from math import comb,gcd
from collections import defaultdict,Counter
from fractions import Fraction
from itertools import product
from functools import lru_cache
from hashlib import sha256
P={5:(1,2),7:(1,4,5),11:(1,5,7)}
# y = zeta^(1/2). Start from (y+y^-1)^k. Logarithmic q derivative
# of all strictly positive degrees in the author's (1.15) gives this recurrence.
def author(k,D):
    h=[{k-2*i:comb(k,i) for i in range(k+1)}]
    for n in range(1,D+1):
        v=defaultdict(int)
        for m in range(1,n+1):
            for r in range(1,n//m+1):
                multiplier=k*m*(-1)**(r+1)
                for e,z in h[n-m*r].items():
                    v[e+2*r]+=multiplier*z
                    v[e-2*r]+=multiplier*z
        assert all(c>=0 and c%n==0 for c in v.values())
        h.append({e:c//n for e,c in v.items() if c})
    return h
# Independently multiply individual color factors in x, with no binomial coefficients.
def colored(k,D):
    a=[defaultdict(int) for _ in range(D+1)];a[0][0]=1
    for m in range(D+1):
        for s in ([1,-1] if m else [1]):
            for _ in range(k):
                for n in range(D,m-1,-1):
                    for i,v in list(a[n-m].items()):a[n][i+s]+=v
    return a
def beta(k,j):return Fraction(k,2)-j
def shift(k,j,n):return 24*k*n+12*j*(k-j)-k*k
def delta(p,k,j):
    c=12*beta(k,j)**2-2*k*k
    assert c.denominator==1
    return int(c)*pow(24*k,-1,p)%p
def eu(D,e):
    s=[1]+[0]*D
    for i in range(1,D+1):
        for r in range(D,0,-1):
            s[r]+=sum((-1)**j*comb(e,j)*s[r-i*j] for j in range(1,min(e,r//i)+1))
    return s
def conv(x,y):
    return [sum(x[i]*y[n-i] for i in range(n+1)) for n in range(len(x))]
def power(x,n):
    r=[1]+[0]*(len(x)-1)
    while n:
        if n&1:r=conv(r,x)
        x=conv(x,x);n//=2
    return r
def moments(p,k,s,offset,w):
    # s[n] at Q^(offset+24*k*n). Recompute the *integer*, scaled operator.
    N=24*k; D=len(s)-1
    def eisen(mult,d,c=1):
        return [c]+[mult*sum(m**d for m in range(1,n+1) if n%m==0) for n in range(1,D+1)]
    a=eisen({5:240,7:-504,11:-264}[p],p-2)
    b=eisen({5:-504*691,7:480*691,11:65520}[p],p,691)
    e2=eisen(-24,1)
    dif=[i-691*j for i,j in zip(b,conv(a,e2))]
    assert all(t%p==0 for t in dif)
    f=s[:];allf=[s]
    for t in range(p-1):
        der=[(offset+N*n)*v for n,v in enumerate(f)]
        f=[691*x+2*k*(w+(p+1)*t)*y for x,y in zip(conv(a,der),conv(dif,f))]
        assert all((v-s[n]*(691*(offset+N*n))**(t+1))%p==0 for n,v in enumerate(f))
        allf.append(f)
    first=conv(power(a,p+1),s)
    for n,v in enumerate(f):
        assert ((691*N)**(p-1)*first[n]-v-s[n]*int((offset+N*n)%p==0))%p==0
    return allf
def check_source():
    seeds=[];counts=Counter();late=[];sign=0;coefhash=sha256()
    for k in list(range(1,53))+[121+1,11**3+1]:
        eligible=[p for p in P if k%p in P[p]]
        if not eligible and k!=24:continue
        D=42 if k<100 else 15
        h=author(k,D)
        if k<100:
            raw=colored(k,12)
            for n,a in enumerate(raw):
                assert {k-2*j:v for j,v in a.items()}==h[n]
                counts['all signed products']+=len(a)
                coefhash.update(str(sorted(a.items())).encode())
        for n,b in enumerate(h):
            for e,v in b.items():
                j=(k-e)//2
                assert e%2==k%2 and 2*beta(k,j)==e and h[n][-e]==v
                assert shift(k,j,n)==24*k*n+2*k*k-3*e*e
                if j<0:assert n+j>=0 and h[n+j][k+2*j]==v
        if k==24:
            assert not eligible and delta(5,24,9)!=3
            assert all(h[n].get(6,0)%5==0 for n in range(3,D+1,5))
            print('Outside families: (5,24,beta=3) delta',delta(5,24,9),'other progression 3 zero through',D)
        for p in eligible:
            assert gcd(p,24*k*k*691)==1
            counts['pairs']+=1
            for j in range(k//2+1):
                e=k-2*j; d=delta(p,k,j)
                assert [r for r in range(p) if shift(k,j,r)%p==0]==[d]
                if d==0:counts['delta=0']+=1
                if not e:counts['beta=0']+=1
                counts['charges']+=1
                c=[b.get(e,0) for b in h]
                assert c[0]==comb(k,j)
                assert all(c[n]%p==0 for n in range(d,D+1,p))
                for r in range(p):
                    if r==d:continue
                    n=next((n for n in range(r,D+1,p) if c[n]%p),None)
                    if n is None:counts['inconclusive other classes']+=1
                    else:
                        counts['noncanonical witnesses']+=1
                        late.append((n//p,k,p,j,r,n,c[n]%p))
                if k<p:
                    seeds.append((p,k,j,d,c[d]//p))
                    unit=eu(12,p); s=conv(c[:13],unit)
                    o=k*(p-k)+12*j*(k-j)
                    assert all(v%p==0 for n,v in enumerate(s) if (o+24*k*n)%p==0)
                    moments(p,k,s,o,(p-1)//2)
                # deliberate sign error in the n=0 charge
                if j==1 and h[0].get(k+2*j,0)!=c[0]:sign+=1
    print('Exact q-derivative vs color subsets, digest',coefhash.hexdigest())
    print('Counts',dict(counts),'sign-sensitive j=1 instances',sign)
    print('Latest observed witness (n,k,p,j,r,pn+r,c mod p)',max(late))
    print('Canonical table p,k,j,delta,quotient',seeds)
    assert len(seeds)==18 and sign and counts['delta=0'] and max(late)[0]>0
# Unfold before reduction. Retain the phase as a basis vector T^h in F_p[T]/(T^k-1).
# This tests multiplicities for all kth roots, including both endpoints of even k.
def check_cusps():
    counts=Counter();extra=[];table=[];deriv=0;wrong=0
    for p,rows in P.items():
        sq={i*i%p for i in range(1,p)}
        for k in range(1,121):
            if k%p not in rows:continue
            h=author(k,3);N=24*k
            x=shift(k,0,0)%p
            t=next(t for t in [1,2,3] if shift(k,0,t)%p and (shift(k,0,t)*pow(x,-1,p))%p not in sq and h[t][k]%p)
            if k<p:table.append((p,k,t,x,shift(k,0,t)%p,h[t][k]%p))
            for z in [0,t]:
                terms=[]
                for r in range(k):
                    b=Fraction(r*(k-r),2*k)
                    if b.denominator==1 and b<=z:
                        terms.append((r,h[int(z-b)].get(k-2*r,0)))
                        if r and r*2<=k:extra.append((p,k,r,int(b),int(z-b)))
                for j in range(k//2+1):
                    v=[0]*k
                    for r,c in terms:v[(j*r)%k]+=c
                    assert v[0]%p==h[z][k]%p!=0 and not any(c%p for c in v[1:])
                    counts['unfolded rows']+=1
            for a in range(1,p):
                assert any((shift(k,0,z)-a*u*u)%p==0 for z in [0,t] for u in range(1,p))
            M=24*k*k
            for add in [0,1,103]:
                b=(-pow(p,-1,M))%M+add*M;m=p*b
                d=(m+1)*k*k;L=d+(m+1)//24; w=12*p*L-(m+1)//2; e=N*p*L-d
                assert b>0 and (m+1)%M==0 and w>=0 and w%2==0 and e>=0 and (e+k*k)%p==0
                counts['distinct lift exponents']+=1
                # Formal jets through q^12, normalized s0=1. Model positive terms of
                # U^(pL) C0^(pb) by exact binomial expansion from an independently
                # generated product. Changing b by a full period changes these jets.
                if k<p:
                    c0=[q[k] for q in author(k,12)]
                    U=eu(12,24)
                    aux=conv(power(U,p*L),power(c0,m))
                    assert aux[0]==1 and all(z%p==0 for n,z in enumerate(aux) if n%p)
                    for j in range(k//2+1):
                        src=[q[k-2*j] for q in author(k,12)]
                        s=conv(src,aux);o=e+12*j*(k-j)
                        fs=moments(p,k,s,o,w)
                        for a,u in product(range(1,p),repeat=2):
                            b0=pow(691*a,-1,p);iv=pow(u,-1,p)
                            for n in range(13):
                                def sel(v):
                                    return sum(fs[i][n]*pow(b0,i,p)*pow(v,w+(p+1)*i,p) for i in range(1,p))%p
                                expected=(-pow(iv,w,p)*s[n]*int((shift(k,j,n)-a*u*u)%p==0))%p
                                assert sel(iv)==expected
                                if bool(sel(u))!=bool(expected):wrong+=1
                                deriv+=1
                        for a in range(p):
                            chosen=[z if (shift(k,j,n)-a)%p==0 else 0 for n,z in enumerate(src)]
                            assert all((v-s[n]*int((o+n*N-a)%p==0))%p==0 for n,v in enumerate(conv(chosen,aux)))
    assert wrong and len(extra)==6
    print('Edge table',table)
    print('Other integral offsets at selected indices',extra)
    print(dict(counts),'graded integer jet selector tests',deriv,'wrong-orientation support mismatches',wrong)
def cov():
    # Drop the common S scalar. Compare exponents modulo 24k in S W = W' S
    # and T W = W' T on all basis vectors. This includes negative labels.
    checks=0
    for k in [1,2,4,5,7,8,9,11,16,25]:
        N=24*k
        def phase(a,b,j):return 12*k*(a+b)+12*a*b+24*b*j
        def T(j):return shift(k,j%k,0)
        for j,a,b in product(range(k),range(-3,4),range(-3,4)):
            c=phase(a,b,j)
            assert (c-phase(a+2*k,b,j))%N==0
            assert (T(j+a)+c-T(j)-phase(a,b-a,j))%N==0
            for i in range(k):
                assert (c+24*i*(j+a)-phase(-b,a,i+b)-24*(i+b)*j)%N==0
                checks+=1
    print('S/T phase tests',checks)
if __name__=='__main__':
    check_source();check_cusps();cov()
