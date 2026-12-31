"""Complete the additional p=5 checks on the two large k in challenge.py.
C_z = q^h C_i under the charge reflection and Jacobi translation.
For k=1332, use F^82 (1 + x^625)^2 modulo (5,q^625)."""
from delayed import *
def run(k):
    p=5;r=82 if k==1332 else 122
    D=130
    a,b=digit_method(p,r,D)
    f=[[x%p for x in conv([a.get((i,n),0) for n in range(D+1)],b)] for i in range(r//2+1)]
    trace=author(k,15);obs=[]
    for j in range(k//2+1):
        offsets=[]
        for l,m in ([(0,1),(625,2),(1250,1)] if k==1332 else [(0,1)]):
            z=j-l;i=min(z%r,(-z)%r)
            h,t=divmod(z*(z-r)-i*(i-r),2*r)
            assert t==0 and h>=0
            offsets.append((i,h,m))
        cutoff=min(min(h for i,h,m in offsets)+D,624)
        def at(n):return sum(m*f[i][n-h] for i,h,m in offsets if h<=n)%p
        assert all(at(n)==trace[n].get(k-2*j,0)%p for n in range(16))
        for d in range(p):
            n=next((t for t in range(d,cutoff+1,p) if at(t)),None)
            if d==delta(p,k,j):assert n is None
            else:
                assert n is not None,(k,j,d,offsets,cutoff)
                obs.append((n,j,d,n//p,at(n)))
    print(k,p,len(obs),'noncanonical witnesses; maximal (degree,j,delta,n,residue)',max(obs))
if __name__=='__main__':run(122);run(1332)
