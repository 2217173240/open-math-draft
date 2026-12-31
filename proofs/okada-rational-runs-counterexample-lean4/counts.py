"""Exact counts for Okada 2612.37252, independent of the author's programs.
E and N denote east and north. All grade weights are binomial coefficients.
No third-party packages. python3 -B counts.py runs cross-checks.
"""
from math import comb,gcd,prod
from itertools import product,combinations
from collections import defaultdict
from fractions import Fraction

def word(m,p,q):
    assert m>=3 and q>=2 and q<p and 2*p<=m*q and gcd(p,q)==1
    return ''.join('E'+'N'*(i*p//q - (i-1)*p//q) for i in range(1,q+1))

def literal(W,m):
    """TeX 330–448 and 652–752. No total-horizontal-grade filter or stack."""
    for g in product(range(m+1),repeat=len(W)):
        H=[0];B=[0];owned={i:[] for i,x in enumerate(W) if x=='E'}
        for i,t in enumerate(W):
            H.append(H[-1]+(g[i] if t=='E' else -1))
            B.append(B[-1]+(1 if t=='E' else -g[i]))
            if H[-1]<0:break
            if t=='N':
                owner=max(k for k in range(i+1) if H[k]<=H[-1])
                owned[owner].append(i)
        else:
            if B[-1]!=1:continue
            roots=[s for s,v in owned.items() if len(v)==g[s]>0]
            if 0 not in roots or owned[0][-1]!=len(W)-1:continue
            if all(B[i+1]>=B[s+1] for s in roots for i in owned[s]):
                yield g,prod(comb(m,x) for x in g)

def by_stack(W,m,variant='standard',stats=False):
    """Direct DP on pending horizontal units labeled by post-E balance.
    Merge prefixes with identical pending balances and current balance.
    """
    choose=[comb(m,k) for k in range(m+1)]
    rem=W.count('N');state={((),0):1}
    peak=1
    for i,t in enumerate(W):
        nxt=defaultdict(int)
        if t=='E':
            for (s,b),a in state.items():
                for j in range(int(i==0),min(m,rem-len(s))+1):
                    nxt[s+(b+1,)*j,b+1]+=a*choose[j]
        else:
            rem-=1
            for (s,b),a in state.items():
                if not s or (len(s)==1 and i+1<len(W)):continue
                low=s[-1]
                if variant=='global-only':low=1
                elif variant=='pre-E':low-=1
                for k in range(min(m,b-low)+1):
                    if b-k>1+rem*m:continue
                    nxt[s[:-1],b-k]+=a*choose[k]
        state=nxt
        peak=max(peak,len(state))
    answer=state.get(((),1),0)
    return (answer,peak) if stats else answer

def by_dde(W,m,N,all_rot=False):
    """TeX eq. (4.21) (definition labeled eq:recursion), divided differences.
    Use one nonnegative integer per polynomial in u, in radix 2**bits.
    Every fixed length h counts a subset of all colored strings of length h,
    of size (2**m)**h, so no digit carries. Each right shift drops low degrees.
    """
    L=len(W);H=L*N
    starts=[i for i,x in enumerate(W) if x=='E']
    bits=m*H+1; mask=(1<<bits)-1
    C=[comb(m,k) for k in range(m+1)]
    def D(x):
        return sum(c*(x>>(bits*k)) for k,c in enumerate(C))
    A={a:[[0]*(m+2) for _ in range(H+1)] for a in starts}
    for a in starts:A[a][1]=[0]+C[1:]+[0]
    for h in range(2,H+1):
        for a in starts:
            row=A[a];cur=row[h];prev=row[h-1]
            if W[(a+h-1)%L]=='E':
                # A completed child ends in N, so no product contribution here.
                for j in range(1,m+1):
                    cur[j]=prev[j]<<bits
                continue
            for j in range(m):
                cur[j]=D(prev[j+1])
            for r in range(1,h-1):
                b=(a+r)%L
                if b not in A:continue
                suffix=A[b][h-r][0]
                if not suffix:continue
                pref=row[r]
                for j in range(1,m+1):
                    cur[j]+=(pref[j]*suffix)<<bits
    seq={a:[A[a][h][0]&mask for h in range(L,H+1,L)] for a in starts}
    return seq if all_rot else seq[0]

def leads(seq,shift):
    """All available leading determinants by fraction-free elimination."""
    n=(len(seq)+1-shift)//2
    M=[[seq[i+j+shift] for j in range(n)] for i in range(n)]
    d=[1]
    for t in range(n):
        p=M[t][t]
        d.append(p)
        if p<=0:return d
        for i in range(t+1,n):
            for j in range(i,n):
                q,r=divmod(p*M[i][j]-M[i][t]*M[t][j],d[-2])
                assert r==0
                M[i][j]=M[j][i]=q
    return d

def sfrac(seq):
    d=leads(seq,0);e=leads(seq,1)
    ret=[Fraction(seq[0])]
    for k in range(1,len(e)):
        ret.append(Fraction(e[k]*d[k-1],d[k]*e[k-1]))
        if k+1<len(d):
            ret.append(Fraction(d[k+1]*e[k-1],e[k]*d[k]))
    return ret

def reconstruct(alpha):
    # Jacobi-Stieltjes tail F_i = 1 + a_i x F_i F_{i+1}.
    f=[Fraction(1)]
    for x in reversed(alpha[1:]):
        g=[Fraction(1)]
        for i in range(len(f)):
            g.append(x*sum(f[j]*g[i-j] for j in range(i+1)))
        f=g
    return [a*alpha[0] for a in f]

def det(M):
    if not M:return 1
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in M[1:]]) for j,x in enumerate(M[0]))

def checks():
    W=word(3,3,2); assert W=='ENENN'
    pub=[33,1712,141630,14591502,1711451612,218702781864,29702342619483]
    print('literal',list(literal(W,3)))
    for n in (1,2):
        entries=list(literal(W*n,3))
        print('literal periods, grade vectors, weighted sum',n,len(entries),sum(v for _,v in entries))
        assert sum(v for _,v in entries)==pub[n-1]
    s=[by_stack(W*n,3,stats=True) for n in range(1,8)]
    print('stack (counts, peak states)',s)
    a=by_dde(W,3,7,True)
    print('recurrence including each E-start rotation',a)
    assert [v for v,_ in s]==a[0]==pub
    for i,seq in a.items():
        assert [by_stack((W[i:]+W[:i])*n,3) for n in (1,2,3)]==seq[:3]
    for k in (0,1):print('leading',k,leads(pub,k))
    assert leads(pub,0)==[1,33,1742846,191757979454860,47100294219268047658261620]
    count=0
    for n in range(1,5):
        idx=list(combinations(range(4),n))
        for r,c in product(idx,repeat=2):
            assert det([[pub[i+j] for j in c] for i in r])>0
            count+=1
    print('strict minors',count)
    alpha=sfrac(pub);print('S-fraction',*alpha)
    assert reconstruct(alpha)==pub
    for mode in ('global-only','pre-E'):
        print(mode,[by_stack(W*n,3,mode) for n in (1,2,3)])
    for m,p,q in [(3,4,3),(4,3,2),(4,5,3),(5,5,2),(6,7,3)]:
        W=word(m,p,q); v=by_dde(W,m,3)
        print('crosscheck',m,p,q,W,v)
        assert v==[by_stack(W*n,m) for n in (1,2,3)]
    print('passed')

if __name__=='__main__':checks()
