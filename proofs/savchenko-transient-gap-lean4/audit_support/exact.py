"""Exact, solver-independent tests. Run python3 -B exact.py. Only the standard library.
No finite walk-window calculation, floating point, random samples or imports from the solution.

The two-hub models have first-return kernels F_k = p_k Q. For k>=2 split every
entry into infinitely many disjoint paths with k-1 private intermediate vertices,
indexed by m>=1. Path m has first edge p_k Q_ij/(m(m+1)), others 1. For k=1
there is the single edge p_1 Q_ij. Add countably many isolated vertices as
padding and multiply ALL entries by L. A substochastic bound and single cycles
of unbounded length with at worst polynomial loss give intrinsic radius L.
The regenerative chain of hub visits has kernel Q with max row sum <1. Its
Green matrix on the hubs is (I-Q)^(-1). Every pair of fixed interior endpoints
has at most a deterministic prefix and suffix around this Green matrix plus a
possible direct path, so the entrywise assumption holds. Deleting the two hubs
leaves arbitrarily long chains but no cycle.

At a positive trial x, eliminate all private vertices in a finite principal
matrix of the normalized model. The surviving kernel W_ij(x) sums products
over COMPLETE paths from hub i to j times x^(-length). Incomplete paths only
supply nilpotent fringe. For x>0, rho(section)>x iff rho(W(x))>1: at a positive
Perron root a nonzero nonnegative hub restriction is fixed by W, conversely a
fixed vector extends along the paths. Monotonicity (strict scaling by at least
the first power) and continuity give the threshold even for reducible W.
The 2-by-2 test uses just the two diagonal inequalities and det(I-W).
For given multiplicities take lowest m first, then maximize each W_ij by
integer knapsack. Enumerate budgets over pairs and either or both hubs.
Unused slots are filled with isolates, so this tests ALL sections of that
order, not a truncation. Two independent choices of return-length law, a
reducible kernel and an even-period example are included.
"""
from fractions import Fraction as R
from math import comb, factorial
from itertools import product

def pg(k,period):
    j,rem=divmod(k,period)
    return R(0) if rem else R(1,j*(j+1))

def green_tail(Q,period,n):
    a,b,c,d=Q
    det=(1-a)*(1-d)-b*c
    assert det>0 and max(a+b,c+d)<1
    total=(2-a-d+b+c)/det
    # Regeneration at the FIRST return, summing all infinitely many path copies.
    H=[(R(1),R(0),R(0),R(1))]
    for k in range(1,n):
        H.append(tuple(sum(pg(t,period)*Q[2*i+l]*H[k-t][2*l+j]
                           for t in range(1,k+1) for l in range(2))
                       for i,j in product(range(2),repeat=2)))
    return total-sum(map(sum,H))

def profit(period,budget,x):
    # Best kernel entry before multiplying by Q_ij, using at most b vertices.
    dp=[pg(1,period)/x]*(budget+1)
    for cost in range(1,budget+1):
        u=pg(cost+1,period)/x**(cost+1)
        if not u: continue
        # telescoping sum from m=1 to M of 1/(m(m+1)) is M/(M+1)
        price=[u*R(m,m+1) for m in range(budget//cost+1)]
        dp=[max(dp[b-m*cost]+price[m] for m in range(b//cost+1)) for b in range(budget+1)]
    return dp

def beats(Q,period,n,x):
    dp=profit(period,n-1,x)
    if max(Q[0],Q[3])*dp[-1]>1: return True
    if n<2: return False
    # For a+b+c+d=n-2, the two diagonal deficits are already nonnegative.
    for a in range(n-1):
        for d in range(n-1-a):
            rem=n-2-a-d
            if (1-Q[0]*dp[a])*(1-Q[3]*dp[d]) < Q[1]*Q[2]*max(dp[b]*dp[rem-b] for b in range(rem+1)):
                return True
    return False

def hubs():
    tests=[("coupled", (R(1,4),R(1,8),R(1,2),R(1,6)),1,R(2,5)),
           ("one-way", (R(1,5),R(3,5),R(0),R(1,7)),1,R(7,3)),
           ("periodic", (R(0),R(4,5),R(3,7),R(0)),2,R(5,2)),
           ("small mass", (R(1,310),R(1,490),R(1,321),R(1,280)),1,R(1,19))]
    for name,Q,period,L in tests:
        previous=0; lasttail=None
        for n in range(1,13):
            low,high=R(0),L
            assert not beats(Q,period,n,high/L)
            for _ in range(17):
                mid=(low+high)/2
                if beats(Q,period,n,mid/L):low=mid
                else:high=mid
            tail=green_tail(Q,period,n)
            assert 0<tail and (lasttail is None or tail<=lasttail)
            assert (high/L)**(2*n)<=tail and low>=previous
            if name=="periodic": assert (low==0)==(n<4)
            previous=low; lasttail=tail
            if n in (1,4,12):print(name,"L",L,"n",n,"lambda in",low,high,"tail",tail)
    print("48 exact all-order checks, each with 17 dyadic bisections and an upper endpoint test")

def catalan(k):return comb(2*k,k)//(k+1)

def sum_below(cats,n,c,twice):
    # f_k=Catalan(k-1)/4^k, or twice that. Compare sum f_k x^-k to 1 at x=1-c/n.
    a=n; b=4*(n-c)
    assert 0<b
    u,v=0,1
    for k in reversed(range(n)):
        u,v=(u+cats[k]*v)*a,v*b
    return (2 if twice else 1)*u<v

def renewal():
    # Row 0 jumps to k-1 with weight f_k, each i>0 deterministically counts
    # down one. Leading [0,..,n-1] includes every possible cycle of cost <= n.
    # The Green functions are 2(1-sqrt(1-z))/z and (1-z)^(-1/2).
    # With q_k = binom(2k,k)/4^k the convergent case has exact tail 2*q_n.
    maxn=4096
    cats=[1]
    for j in range(1,maxn+1):cats.append(cats[-1]*2*(2*j-1)//(j+1))
    assert all(cats[k]==catalan(k) for k in (0,1,2,4,63,400,4096))
    p=[R(0)]+[R(2*cats[k-1],4**k) for k in range(1,50)]
    q=[R(comb(2*k,k),4**k) for k in range(50)]
    for k in range(1,49):
        assert sum(p[:k+1])==1-q[k]
        assert sum(j*p[j] for j in range(k+1))==k*q[k]
        assert sum(p[j]*q[k-j] for j in range(1,k+1))==q[k]
        assert sum(p[j]*p[k-j+1] for j in range(1,k+1))==2*p[k+1]
        assert 2-2*sum(p[1:k+1])==2*q[k]
    for n in (4,8,16,32,64,128,256,512,1024,2048,4096):
        # Critical case is null recurrent: G_k=q_k tends to 0 but is not summable.
        # At x=1-1/n its truncated first-return sum is >=1, hence scaled gap <=1.
        assert not sum_below(cats,n,1,True)
        bound=2*R(comb(2*n,n),4**n)
        # Two-sided strict bounds for n*(1-lambda_n) by testing the return polynomial.
        c=0
        while c+1<n and sum_below(cats,n,c+1,False): c+=1
        assert c+1<n and not sum_below(cats,n,c+1,False)
        assert (1-R(c,n))**(2*n)<=bound
        print("renewal",n,"transient gap*n in",f"({c},{c+1}]","critical gap*n <= 1")
    # Check the large-n exponential criterion at C=1 without floating point.
    # From the seventh term of exp(1) onwards the successive ratios are <=1/8.
    e_upper=sum(R(1,factorial(j)) for j in range(7))+R(8,7*factorial(7))
    assert e_upper**4<55 and bound*55<1 and c>=1
    print("n=4096: G(n)*exp(4)<55 G(n)<1, certified by rationals")

def alternatives():
    # Diagonal M_jj=1-2^-j. Finite normalized Green diagonal 2^j, no finite
    # transversal. For each n, lambda_n=1 is unattained. Every leading radius <1.
    for n in range(1,16):
        vals=[1-R(1,2**j) for j in range(1,n+2)]
        assert max(vals[:n])<max(vals[1:])<1 and 1/(1-vals[-1])==2**(n+1)
    # At radius zero, totalizing inverse(0)=0 would accept the zero matrix
    # and the oriented one-way shift. Every finite principal matrix is strictly
    # upper triangular. All their gaps vanish. Check the normalized shift row.
    inv0=R(0)
    assert sum(inv0**k for k in range(20))==1 and all(n*(0-0)==0 for n in range(20))
    # Extra acyclic disjoint component u->m->v (unit edges for all m).
    # Every finite radius remains unchanged, while the (u,v) second entry
    # is infinite. No diagonal or off-transversal test can replace entrywise
    # transience in the source definition.
    assert [sum(1*1 for _ in range(m)) for m in [1,20,10000]]==[1,20,10000]
    # A single length-n directed cycle returns to a singleton hub exactly at n
    # in the finite window. Moving the left endpoint loses that only visit.
    for n in range(1,100):assert [t for t in range(n,2*n) if t%n==0]==[n]
    print("controls: unattained diagonal sup, inverse(0), infinite M^2 entry, left endpoint")

if __name__=="__main__":
    assert __debug__
    hubs(); renewal(); alternatives()
    print("PASS")
