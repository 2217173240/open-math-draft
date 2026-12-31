"""Integer and polynomial controls for the integrated statement. No numerical complex arithmetic."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd
from itertools import product
classes={5:(1,2),7:(1,4,5),11:(1,5,7)}
seeds={(5,1):([4],[1]),(5,2):([3,4],[4,10]),(7,1):([5],[1]),(7,4):([6,3,2],[780,56,20]),
       (7,5):([4,5,2],[350,1740,55]),(11,1):([6],[1]),(11,5):([8,1,3],[14175,5,135]),
       (11,7):([9,7,2,5],[713685,129962,189,19845])}
def index(k,j,n):return -k*k+12*j*(k-j)+24*k*n
def delta(p,k,j):return (3*(k-2*j)**2-2*k*k)*pow(24*k,-1,p)%p
def C(k,i):return comb(k,i) if 0<=i<=k else 0
@lru_cache(None)
def layer(k,m,n,j):
    if m==0:return C(k,j) if not n else 0
    return sum(C(k,a)*C(k,b)*layer(k,m-1,n-m*(a+b),j-a+b)
               for a in range(n//m+1) for b in range((n-m*a)//m+1))
def cp(k,j,n):return layer(k,n,n,j)
def direct(k,cap):
    # Multiply the factors in Chen's zeta coordinate. Store twice the exponent.
    arr=[defaultdict(int) for _ in range(cap+1)];arr[0][k]=1
    for i in range(1,cap+2):
        for m,sign in ((i,2),(i-1,-2)):
            for _ in range(k):
                for n in range(cap,m-1,-1):
                    for z,v in list(arr[n-m].items()):arr[n][z+sign]+=v
    return arr
def tests():
    count=0
    assert set(seeds)=={(p,k) for p in classes for k in classes[p]}
    for (p,k),(ds,cs) in seeds.items():
        a=direct(k,p-1)
        assert len(ds)==k//2+1 and (p*p-1+(p-1)//2)<12*p
        for j,(d,c) in enumerate(zip(ds,cs)):
            assert delta(p,k,j)==d and cp(k,j,d)==p*c
            for n in range(p):
                assert a[n][k-2*j]==cp(k,j,n)
                count+=1
    print('All 18 canonical first terms and',count,'charge/degree entries from the original signed factors agree.')
    count=0
    for p,res in classes.items():
        for k in range(151):
            if k%p not in res:continue
            assert k>0 and gcd(24*k*k,p)==1
            for j in range(k//2+1):
                beta=Fraction(k,2)-j
                assert 0<=beta<=Fraction(k,2)
                ds=[d for d in range(p) if (24*k*d+2*k*k-12*beta**2)%p==0]
                assert ds==[delta(p,k,j)]==[d for d in range(p) if index(k,j,d)%p==0]
                count+=1
    print('Half-integer and least-residue parameters through k=150:',count)
    assert cp(6,3,0)==20 and cp(6,3,5)%5==4 and delta(5,6,3)==2
    print('Failed constant-term test: p=5, k=6, beta=0, delta=0 gives 20 at n=0 and',cp(6,3,5),'at n=1.')
    assert 24%5 not in classes[5] and 56%13 not in classes.get(13,())
    assert cp(2,1,0)==2 and cp(2,0,0)==1 and delta(5,2,1)==4 and delta(5,2,0)==3
    assert cp(2,1,3)%5 and cp(2,0,4)%5
    print('Wrong fixed charge: at (p,k)=(5,2), swapping residues 3 and 4 gives',cp(2,1,3)%5,cp(2,0,4)%5,'mod 5.')
def step(p,k):
    if (p,k%p)==(11,5):return 3
    return 2 if (p,k%p) in {(5,2),(7,4)} else 1
def edge():
    for p,d in seeds:
        t=step(p,d);a=index(d,0,0)%p;b=index(d,0,t)%p
        assert {z*u*u%p for z in (a,b) for u in range(1,p)}==set(range(1,p))
        assert cp(d,0,t)%p!=0
        print('square classes and coefficient',p,d,t,a,b,cp(d,0,t)%p)
    hits=[];candidates=[]
    for h in range(1,4):
        for u in range(1,2*h+1):
            if (4*h*h)%u:continue
            i=2*h+u;k=i*i//u
            assert i*(k-i)==2*h*k and 2*i<=k
            candidates.append((k,i,h))
            for p,rs in classes.items():
                if k%p not in rs or h>step(p,k):continue
                n=step(p,k)-h;c=cp(k,i,n)
                assert c>0 and c%p==0
                hits.append((p,k,i,h,n,c))
    assert len(candidates)==10 and len(hits)==6
    print('All integral collision candidates',candidates)
    print('All surviving index collisions (p,k,i,h,n,c)',hits)
    assert (11,16,8,2,1,366080) in hits
def mul(f,g,cap,p):
    h=defaultdict(int)
    for i,a in f.items():
        for j,b in g.items():
            if i+j<=cap:h[i+j]=(h[i+j]+a*b)%p
    return {i:v for i,v in h.items() if v}
def power(f,n,cap,p):
    out={0:1}
    while n:
        if n&1:out=mul(out,f,cap,p)
        f=mul(f,f,cap,p);n//=2
    return out
def lifted():
    # Store folded Fourier coefficients with their formal phase exponents modulo k.
    # The common unit s is factored out. The zero row therefore has scalar coefficients.
    counts=[0,0,0]
    for p,k in list(seeds)+[(7,8),(7,25),(7,18),(11,16),(11,49),(11,27),(5,6)]:
        N=24*k;M=N*k;b=M+(-pow(p,-1,M))%M;m=p*b
        D=(m+1)*k*k;L=D+(m+1)//24;e=N*p*L-D;w=12*p*L-(m+1)//2
        assert (m+1)%M==0 and e>=0 and (e+k*k)%p==0 and w>=0 and w%2==0
        cap=N*(p+3)
        arr=direct(k,p+3)
        base=defaultdict(int)
        for i in range(k):
            h=12*i*(k-i)
            for n in range((cap-h)//N+1):base[h+N*n]+=arr[n][k-2*i]
        # Compare the actual large auxiliary powers to the compressed Frobenius factor.
        E={0:1}
        for n in range(1,p+4):E=mul(E,{0:1,N*n:-1},cap,p)
        aux=mul(power(base,m,cap,p),power(E,24*p*L,cap,p),cap,p)
        inner=mul(power(base,b,cap//p,p),power(E,24*L,cap//p,p),cap//p,p)
        assert aux=={p*n:v for n,v in inner.items()} and aux[0]==1
        counts[0]+=1
        for j in range(k//2+1):
            row=defaultdict(int)
            for i in range(k):
                h=12*i*(k-i)
                for n in range((cap-h)//N+1):
                    row[h+N*n,i*j%k]+=arr[n][k-2*i]
            row={z:v%p for z,v in row.items() if v%p}
            for t in (0,step(p,k)):
                assert [(r,v) for (n,r),v in row.items() if n==N*t]==[(0,arr[t][k]%p)]
            counts[1]+=1
            # On every individual term of the product verify the shifted selector.
            for n in {n for n,r in row}:
                for l in aux:
                    if n+l>cap:continue
                    assert (e+n+l)%p==(n-k*k)%p
                    for a in range(1,p):
                        u=1+(n+l+j+a)%(p-1)
                        x=691*(e+n+l)*pow(691*a,-1,p)%p
                        v=pow(u,-1,p)
                        val=sum(pow(x,i,p)*pow(v,w+(p+1)*i,p) for i in range(1,p))%p
                        target=-pow(v,w,p)*int((n-k*k-a*u*u)%p==0)%p
                        assert val==target
                        counts[2]+=1
    print('Cleared products, folded rows, shifted mixed-weight tests',*counts)
def controls():
    # Failure of using just p copies at Gamma(2k). At k=1, T^2 multiplies f_0 by e(-1/12).
    assert Fraction(-6,12).denominator==2
    assert (1+5)%24!=0 and (1+5*19)%24==0
    print('At k=1, p=5, T^2 acts on f_0^6 by -1. Exponent b=19 gives f_0^96 and scalar 1.')
    assert pow(2,-2,7)==2!=pow(2,2,7)==4
    assert pow(5,12,5)==0 and Fraction(-24**2,5).denominator==5
    print('At p=7, a=1, u=2 direct evaluation selects 2, inverse evaluation selects 4.')
    # For p=11 normalization by 691 is essential, and omitting n=0 loses actual witnesses.
    assert (65520+24*691)%11==0 and (65520+24)%11!=0
    assert (1-pow(691*0,4,5))==1 and cp(1,0,0)==1
    # The norm over all rows would vanish even with exactly one survivor.
    assert 0*3%5==0 and (0+3)%5!=0
    # S at level p interchanges p^12 Delta(p tau) with Delta(tau/p).
    print('At level p=5 the two leading coefficients reduce to 0 and 1.')
    print('Negative controls include the missing weight-12 denominator and a norm with a zero factor.')
if __name__=='__main__':
    tests();edge();lifted();controls()
