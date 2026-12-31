"""Two exact calculations from Chen (1.15), without importing the solver or using layer.
Run python3 -B independent.py. In this file q-exponents are degrees, t is the
twice-zeta exponent, and j denotes the exponent of x=zeta^(-1)."""
from math import comb, gcd
from fractions import Fraction as F
from collections import defaultdict,Counter

CLASSES={5:{1,2},7:{1,4,5},11:{1,5,7}}
def integer(x,d):
    q,r=divmod(x,d)
    assert not r and q>=0
    return q

def rows(k,D,lower):
    # Newton's identities in a row marker, not the Laurent variable. The
    # power sum for length i is k*q^(i*start)/(1-q^i). Upper entries cost
    # h+1, lower entries h, for h >= 0, in each of k distinguishable colors.
    start=0 if lower else 1
    A=[[1]+[0]*D]
    for r in range(1,D+(k if lower else 0)+1):
        tmp=[0]*(D+1)
        for i in range(1,r+1):
            v=A[r-i]
            sign=k if i%2 else -k
            for a in range(i*start,D+1,i):
                for t in range(D+1-a):
                    tmp[t+a]+=sign*v[t]
        A.append([integer(t,r) for t in tmp])
    return [[(r,row[n]) for r,row in enumerate(A) if row[n]] for n in range(D+1)]

def counts(k,D):
    U=rows(k,D,False);L=rows(k,D,True)
    tab=[]
    for n in range(D+1):
        row=defaultdict(int)
        for d in range(n+1):
            for a,x in U[d]:
                for b,y in L[n-d]:
                    row[k+2*a-2*b]+=x*y
        tab.append(dict(row))
    return tab

def logarithmic(k,D):
    # q*d/dq of the stripped Laurent product, divided by itself.
    C=[{j:comb(k,j) for j in range(k+1)}]
    for n in range(1,D+1):
        tmp=defaultdict(int)
        for h in range(1,n+1):
            for r in range(1,n//h+1):
                c=h*k*(1 if r%2 else -1)
                for j,x in C[n-r*h].items():
                    tmp[j-r]+=c*x
                    tmp[j+r]+=c*x
        C.append({j:integer(x,n) for j,x in tmp.items() if x})
    return C

def source(k,p,B):
    # Solve the actual rational congruence by exhaustive search through > 3 periods.
    beta=F(B,2)
    assert (beta-F(k,2)).denominator==1 and 0<=beta<=F(k,2)
    t=12*beta*beta
    assert t.denominator==1 and t>=0
    sols=[d for d in range(3*p+1) if (24*k*d+2*k*k-int(t))%p==0]
    assert sols==list(range(sols[0],3*p+1,p))
    return sols[0]

def arithmetic():
    hist=Counter();boundary={}
    for k in range(0,321):
        # Offset set vs parity criterion vs integral-j parametrization.
        bets={F(k,2)+z for z in range(-k,2) if 0<=F(k,2)+z<=F(k,2)}
        assert bets=={F(b,2) for b in range(k%2,k+1,2)}=={F(k,2)-j for j in range(k//2+1)}
        assert min(bets)==F(k%2,2) and max(bets)==F(k,2)
        for p,res in CLASSES.items():
            if k%p not in res:continue
            assert k>0 and gcd(24*k*k,p)==1
            N=24*k
            b=pow(-p,-1,N*k)
            m=p*b;d=(m+1)*k*k;L=d+(m+1)//24;e=N*p*L-d
            assert b>0 and (m+1)%(N*k)==0 and e>=0 and e+k*k==p*(N*L-b*k*k)
            assert (12*p*L-(m+1)//2)%2==0
            for beta in bets:
                j=F(k,2)-beta
                assert j.denominator==1 and 2*j<=k
                j=int(j)
                B=int(2*beta)
                v=source(k,p,B)
                a=3*(k-2*j)**2-2*k*k
                assert int(12*beta**2)==3*(k-2*j)**2
                assert v==(a*pow(N,-1,p))%p
                assert v<p and (N*v-a)%p==0 and v!=v+p
                # Index test in q^(1/N), including a negative initial index.
                signs=[]
                for r in range(p):
                    I=F(N)*(F(k,12)-beta**2/(2*k)+r)
                    assert I==-k*k+12*j*(k-j)+N*r
                    shifted=e+12*j*(k-j)+N*r
                    assert (shifted-int(I))%p==0
                    if int(I)%p==0:signs.append(r)
                assert signs==[v]
                hist[p,k%p]+=1
                for flag in ['negative' if a<0 else 'nonnegative','zero' if v==0 else 'positive']:
                    boundary.setdefault(flag,(p,k,B,j,a,v))
                if a<0 and v!=0:boundary.setdefault('Nat subtraction fails',(p,k,B,j,a,v))
    print('Arithmetic (p,k mod p) through 320:',dict(sorted(hist.items())),sum(hist.values()))
    print('Boundary samples (p,k,2beta,j,numerator,least):',boundary)
    assert len(hist)==8 and 'zero' in boundary and 'Nat subtraction fails' in boundary
    for p in CLASSES:
        for a in range(1,p):
            for u in range(1,p):
                for t in [u,pow(u,-1,p)]:
                    selected=[]
                    for z in range(p):
                        y=z*pow(a,-1,p)*pow(t,p+1,p)%p
                        v=sum(pow(y,i,p) for i in range(1,p))%p
                        if v:assert v==p-1;selected.append(z)
                    assert selected==[a*pow(t,-2,p)%p]
    assert (pow(2,-2,7),pow(2,2,7))==(2,4)
    assert [(-F(1,24)*2*h)%1 for h in (1,6,96)]==[F(11,12),F(1,2),0]
    print('All nonzero a,u and all tested classes agree. T^2 phases in turns for h=1,6,96 are 11/12,1/2,0.')

def coefficients():
    total=0; negative=0;tested=0;bad=[];witnesses=[];zero=0;canon=0;delayed=0
    examples={};trials=set()
    for p,rs in CLASSES.items():
        for r in rs:
            for i in range(3):trials.add((p,r+i*p))
    trials.update({(5,16),(5,22),(7,25),(11,16),(11,34)})
    for k in sorted({k for p,k in trials}):
        # Two noncanonical progressions still vanished through 4 periods.
        D=max((10 if k in (16,27) else 4)*p-1 for p,c in trials if c==k)
        a=counts(k,D);c=logarithmic(k,D)
        for n in range(D+1):
            assert a[n]=={k-2*j:x for j,x in c[n].items()}
            assert all(t%2==k%2 and v==a[n][-t] for t,v in a[n].items())
            total+=len(a[n]);negative+=sum(j<0 for j in c[n])
        assert a[0][k]==1 and c[0].get(-1,0)==0
        if k in [1,2,6]:examples[k]=c
        for p,color in sorted(trials):
            if k!=color:continue
            assert k%p in CLASSES[p]
            missing=[]
            for B in range(k%2,k+1,2):
                j=(k-B)//2;v=source(k,p,B);tested+=1
                assert a[0][B]==comb(k,j)
                for r in range(p):
                    vals=[a[t][B] for t in range(r,D+1,p)]
                    if r==v:
                        assert all(x%p==0 for x in vals)
                        canon+=len(vals)
                        zero+=int(r==0)
                    else:
                        first=next((n for n,x in enumerate(vals) if x%p),None)
                        if first is None:missing.append((B,r))
                        else:
                            witnesses.append((first,p,k,B,r,vals[first]%p))
                            if first>=4:
                                print('Long delay (p,k,2beta,j,delta), first n, degree, exact coefficient, mod p:',
                                      (p,k,B,j,r),first,p*first+r,vals[first],vals[first]%p)
                            delayed+=int(first>0)
            if missing:bad.append((p,k,missing))
    print('Tested (p,k):',sorted(trials))
    print('Nonzero signed coefficients matched:',total,'including negative x exponents:',negative)
    print('Admissible triples:',tested,'canonical terms checked:',canon,'canonical zero residues:',zero)
    print('Wrong residues witnessed:',len(witnesses),'delayed:',delayed,'latest (n,p,k,2beta,r,value mod p):',max(witnesses))
    print('No witness in finite window (not counted as refutations):',bad)
    C=examples[2]
    print('k=2 at degrees 3,4 with rows j=0,1:',[[C[d][j] for d in (3,4)] for j in (0,1)])
    assert [source(2,5,B) for B in (2,0)]==[3,4]
    assert [C[3][1]%5,C[4][0]%5]==[4,2]
    assert examples[6][0][3]==20 and examples[6][5][3]==61344 and source(6,5,0)==2
    assert examples[6][0][2]==15 and source(6,5,2)==0
    print('k=6 beta=0 scores 20,61344 at 0,5. beta=1 has genuine delta=0 and constant 15.')
    # At k=1,n=3,j=0 the term x q^2 times x^-1 q is lost if j-a+b<0 is discarded.
    assert examples[1][1][-1]==1 and examples[1][3][0]==3
    # The remaining terms are x^(-1)q^3*x and x^(-1)q^2*xq.
    assert examples[1][3][0]-examples[1][1][-1]==2
    assert C[0][1]==2 and C[0].get(-1,0)==0
    print('Dropping the negative intermediate loses 1 of 3 at (k,j,degree)=(1,0,3). Reversing x only loses 2 at (2,1,0).')
    assert F(1,2) not in {F(2,2)-j for j in [0,1]} and 0 not in {F(3,2)-j for j in [0,1]}
    assert 24%5 not in CLASSES[5] and 13 not in CLASSES
    print('Excluded wrong parity beta=1/2 for k=2, beta=0 for k=3, and out-of-table (p,k)=(5,24),(13,56).')
if __name__=='__main__':
    assert __debug__
    arithmetic()
    coefficients()
