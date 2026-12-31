"""Independent search on the original residuals for regular and small t targets.
Only uses primitives from the referee's exact.py. All ranks are rational."""
from exact import (eye, zero, arr, cols, ker, tr, mul, add, rank, basis, possible)
from collections import Counter
from random import Random
rng=Random(810062)
def rand(n,m):return [[rng.randint(-5,5) for _ in range(m)] for _ in range(n)]
def annihilator(cols_as_list,n):return (ker(cols_as_list) or [[0]*n]) if cols_as_list else eye(n)
def shape(A):
    n=len(A);P=eye(n);prev=n;drops=[]
    for _ in range(n+1):
        P=mul(A,P)
        r=rank(P);drops.append(prev-r);prev=r
        if drops[-1]==0:break
    return tuple(i for i in range(len(drops)-1,0,-1) for j in range(drops[i-1]-drops[i]))
def trials():
    counts=Counter();ranksets={}
    for n,k in [(7,2),(7,5),(8,6),(10,7),(11,8)]:
        d=n-k
        V=eye(n)
        for j in range(3):
            # Choose b with three possible relative positions of its image and kernel.
            D=list(range(2-j,n-j))
            b=arr(n,[(i,i-j) for i in range(2,n)])
            assert rank(b)==n-2 and rank(mul(b,b))==n-2-j
            for kind in ['zero','line','two','chain']:
                J={'zero':[],'line':[1],'two':[0,1],'chain':[0]}[kind]
                for r in sorted({0,1,n//2,n-2}):
                    A=arr(n,{'zero':[],'line':[(1,1)],'two':[(0,0),(1,1)],'chain':[(1,0)]}[kind])
                    # Choose target first. Set its first two columns and make its
                    # remaining columns have independent images modulo J.
                    outputs=[x for x in range(n) if x not in J]
                    rng.shuffle(outputs)
                    C=[line[:] for line in A]
                    for i,x in enumerate(outputs[:r]):C[x][i+2]=1
                    for i in range(2,n):
                        for x in J:C[x][i]=rng.randint(-2,2)
                    W=basis(tr(C))
                    assert len(W)==r+len(J)
                    g=zero(n)
                    for y in outputs:
                        for x in range(2,n):g[y][x-j]=C[y][x]
                    assert rank(mul(g,b))==r
                    if W:
                        t=len(ker(mul(g+[V[x] for x in range(n) if x not in D],tr(W))))
                    else:t=0
                    if kind=='chain' and t>d:
                        counts['hard (separate test)']+=1
                        continue
                    for attempt in range(60):
                        if kind=='chain':
                            U=[V[0]]+rand(d-1,n)
                            if len(basis(U+[V[1]]))!=d+1:continue
                            S=U
                        else:
                            U=V[2-len(J):]
                            S=V
                        # Direct equations x in D, gx in U, x in W+U
                        u=len(U)
                        Ksys=cols(mul(annihilator(U,n),g)+annihilator(W+U,n),D)
                        cap=len(ker(Ksys))
                        if cap>u:continue
                        # Rather than draw graphs in a product, sample a residual
                        # directly and fill in the two free columns independently.
                        P=mul(tr(U),rand(u,n))
                        N=add(g,P,-1)
                        for i in set(range(n))-set(D):
                            for row in N:row[i]=rng.randint(-4,4)
                        M=add(C,mul(N,b),-1)
                        if rank(mul(N,N))!=rank(N):continue
                        proj=[row for i,row in enumerate(M) if i not in J]
                        if rank(mul(proj,tr(S)))!=rank(mul(b,tr(S))):continue
                        assert len(basis(U+tr(M)))==u
                        assert tr(M)[:2]==tr(C)[:2]
                        assert tr(C)==add(tr(M),mul(tr(b),tr(N)))
                        for H in (M,N):
                            part=shape(H)
                            assert part in possible(sum(part),k)
                        counts[kind]+=1
                        counts['saturated preimage']+=int(cap==u)
                        counts['rank deficient']+=int(rank(C)<n)
                        counts['at t=d in chain case']+=int(kind=='chain' and t==d)
                        ranksets.setdefault((n,k),set()).add(rank(C))
                        break
                    else:raise AssertionError((n,k,j,kind,r,t))
    print('Direct rational searches',dict(counts))
    print('Ranks represented',[(x,sorted(v)) for x,v in ranksets.items()])
    assert counts['saturated preimage'] and counts['at t=d in chain case']
    print('PASS')
if __name__=='__main__':trials()
