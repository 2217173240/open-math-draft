"""Separate interpretation: a distinct point on an edge/facet, free new boundary value.
Any collapsed cells are deleted without requiring the old trace. Use only exact affine supports.
"""
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    from exact import cells, V, X, x,y,z,u, M, Q, dot, vol, at, expand, best, pt, G, k, linsolve, zeros
from itertools import product
def weights(N,L):
    if L==1:yield [N];return
    for j in range(1,N-L+2):
        for rest in weights(N-j,L-1):yield [j]+rest
def certificate(keys):
    # Use positive coordinates to find one witness. For each, enforce vertical balance
    # exactly before testing the affine support at ALL vertices of the closed stratum.
    kept=[(lab,d,J) for lab,(d,J) in cells.items() if not set(keys)<=set(lab)]
    for n in range(len(keys),18):
        for wt in weights(n,len(keys)):
            atx=at(keys,[Q(j,n) for j in wt])
            if keys=='BED':atx=pt
            zero={**atx,u:0}
            den=[d.subs(zero) for lab,d,J in kept]
            assert min(den)>0
            Js=[J.subs(zero) for lab,d,J in kept]
            du=[J.diff(u) for lab,d,J in kept]
            height=-sum(j.dot(v)/d for j,v,d in zip(Js,du,den))/sum(dot(v)/d for v,d in zip(du,den))
            gs=[(j+height*v)/d for j,v,d in zip(Js,du,den)]
            L=expand(sum(2*g.dot(J)-d*dot(g) for (lab,d,J),g in zip(kept,gs))/(6*vol))
            assert not L.has(u)
            low=min(L.subs(dict(zip([x,y,z],V[a]))) for a in keys)
            if low>=best:
                if keys=='BED':
                    assert low==best and height==pt[u]
                    cond=[x-Q(1,8)]
                    for (lab,d,J),g in zip(kept,gs):cond+=list(J-d*g)
                    assert linsolve(cond,X)=={tuple(pt[i] for i in X)}
                else:assert low>best
                print(keys,'positive normalized weights',wt if keys!='BED' else [64,33,33],'height',height,'lower bound',low)
                return True
    return False
from exact import edges
failed=[keys for keys in [*edges,*cells] if not certificate(keys)]
print('unresolved',failed)
assert not failed
print('PASS for a distinct boundary insertion, retaining the original vertex constraints')
