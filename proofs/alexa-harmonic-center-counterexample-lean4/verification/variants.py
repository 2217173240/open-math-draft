"""Counterchecks for changing the collapsed-cell rule or dual coefficient."""
import io,contextlib
from fractions import Fraction as F
with contextlib.redirect_stdout(io.StringIO()):
    import witness as W

def deleted(x,u):
    total=F(0)
    for J in W.faces.values():
        d=W.vol6(J,x)
        assert d>=0
        if d:
            g=W.solve(J,x,u)
            total+=d*W.dot(g,g)/(6*W.vol)
    return total

# This point is a prescribed vertex. A different value violates the trace.
assert deleted(W.P['C'],0)==34
assert deleted(W.P['C'],1)==F(34,3)<W.goal
assert deleted(W.star,W.u0)==W.goal
print('delete collapsed cells at C, prescribed u=0:',deleted(W.P['C'],0))
print('same deletion but inadmissible u=1:',deleted(W.P['C'],1),'<',W.goal)
print('compatible facet lift:',deleted(W.star,W.u0))

def coef(replacement):
    total=F(0)
    for ij,(a,n,w,r) in W.certificate.items():
        if ij=='AC':r=replacement
        total+=2*w*(r*W.dot(n,n)-W.dot(a,n))
    return total
assert coef(0)==-F(256,9) and coef(F(1,2))==0 and coef(1)==F(256,9)
print('coefficient of free u in the affine bound at r_AC=0,1/2,1:',coef(0),coef(F(1,2)),coef(1))
assert W.harm(W.origin)==(F(51,104),F(901,52))
assert W.direct(W.origin,F(1,2))==F(52,3)
print('trial minus harmonic energy at the origin:',F(52,3)-F(901,52))
