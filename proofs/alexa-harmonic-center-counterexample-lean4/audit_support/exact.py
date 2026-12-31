"""Independent symbolic referee calculation. Python 3 / SymPy 1.14.0. No imports from the solver.
The unknowns of each cell are all four affine coefficients, including its intercept.
The lower support is derived in gradient-vector form. No paper r, n, w or gap is used as input.
"""
from itertools import combinations
from collections import defaultdict
from sympy import Matrix as M, Rational as Q, symbols, ones, zeros, expand, cancel, diff, factor, solve, linsolve, simplify, Poly, limit, S

x,y,z,u,t = symbols('x y z u t', real=True)
X = [x,y,z,u]
def dot(a): return a.dot(a)
def clean(v): return v.applyfunc(cancel)
def aff(p): return [*p,1]
def matrix(points): return M([aff(p) for p in points])
def affine_data(points,hs):
    # Rows are base,base,base,apex. All coordinates and heights enter this solve.
    B=matrix(points)
    return B.det().expand(),clean(B.adjugate()*M(hs))
V={k:M(row)/16 for k,row in zip('ABCDE',[(-1,-4,0),(2,8,0),(-1,4,0),(2,-8,-24),(2,-8,24)])}
h={k:S(int(k in 'AB')) for k in V}
H=matrix(V.values())
dep=M([4,2,-4,-1,-1])
assert H.rank()==4 and H.T*dep==zeros(4,1) and dep.dot(M(list(h.values())))==6
assert H.row_join(M(list(h.values()))).rank()==5
for i,d in zip(V,[(-8,-1,0),(0,1,0),(-8,1,0),(0,0,-1),(0,0,1)]):
    assert all(V[i].dot(M(d))>V[j].dot(M(d)) for j in V if j!=i)
def vol6(keys):return matrix([V[i] for i in keys]).det()
vol=sum(abs(vol6(i+'CDE')) for i in 'AB')/6
assert vol==Q(9,64)
assert M.hstack(*[V[i]-V['A'] for i in 'BCD']).det()==-Q(9,64)
print('affine rank 4, lifted rank 5, unique relation',list(dep),'all exposed, volume',vol)
p=M([x,y,z])
cells={}; edges=defaultdict(list)
for tri in combinations(V,3):
    label=''.join(tri)
    sides=[vol6(label+k) for k in V if k not in tri]
    print('candidate',label,'signed determinants at other two vertices',sides)
    assert 0 not in sides
    if sides[0]*sides[1]<0:continue
    if sides[0]<0:label=label[0]+label[2]+label[1]
    d,N=affine_data([V[i] for i in label]+[p],[h[i] for i in label]+[u])
    assert d.subs({x:0,y:0,z:0})>0
    assert max(Poly(q,*X).total_degree() for q in [d,*N])==1
    for v,b in [(V[i],h[i]) for i in label]+[(p,u)]:
        assert expand(N.dot(M(aff(v)))-b*d)==0
    J=N[:3,:]
    for i in label:assert expand(J.dot(V[i]-p)-(h[i]-u)*d)==0
    cells[label]=d,J
    for i,j in zip(label,label[1:]+label[0]):edges[''.join(sorted(i+j))].append((i,j))
assert len(edges)==9 and all(a==b[::-1] for a,b in edges.values())
assert set(cells)=={'BED','BCE','BDC','ADE','AEC','ACD'}
assert expand(sum(d for d,J in cells.values()))==6*vol
print('oriented boundary',sorted(cells),'nine oppositely paired edges, 24 interpolation constraints and 18 spokes proved symbolically')

def energy(loc,skip=False):
    answer=0
    for label,(d,J) in cells.items():
        dd=d.subs(loc); jj=J.subs(loc)
        if dd==0:
            if not skip:assert jj==zeros(3,1)
        else:answer+=dot(jj)/dd
    return cancel(answer/(6*vol))
# Search on BED first, using reflection interchanging D,E as a way to find a candidate.
# On its midline the weight b of B is the trace, and each other weight is (1-b)/2.
b=symbols('b')
mid=M([Q(1,8),b-Q(1,2),0,b])
midline=energy(dict(zip(X,mid)))
print('BED midline normalized energy',factor(midline),'stationary equation',factor(diff(midline,b)))
roots=[v for v in solve(diff(midline,b),b) if v.is_real and 0<v<1]
assert len(roots)==1
B=roots[0]; optimum=mid.subs(b,B); pt=dict(zip(X,optimum)); best=energy(pt)
print('recovered BED weights',B,(1-B)/2,(1-B)/2,'location/lift',list(optimum),'normalized and raw',best,best*vol)
assert optimum==M([Q(1,8),-Q(1,130),0,Q(32,65)]) and best==Q(2534,195) and best*vol==Q(3801,2080)
# Cell energy ||J||^2/d has supporting affine form 2 G.J - d ||G||^2.
# For the collapsed cell choose an arbitrary normal component, then enforce vertical balance.
k=symbols('k')
G={}
for lab,(d,J) in cells.items():
    if d.subs(pt)==0:
        assert lab=='BED'
        G[lab]=M([k,1,0])
        assert all(G[lab].dot(V[i]-V[lab[0]])==h[i]-h[lab[0]] for i in lab)
    else:
        assert d.subs(pt)>0
        G[lab]=J.subs(pt)/d.subs(pt)
support=expand(sum(2*G[lab].dot(J)-d*dot(G[lab]) for lab,(d,J) in cells.items())/(6*vol))
k0,=solve(diff(support,u),k)
L=expand(support.subs(k,k0))
print('BED gradient normal component',k0,'support',L,'excess',factor(L-best))
assert k0==0 and expand(L-best-Q(782,585)*(1-8*x))==0
eqs=[1-8*x]; stiffness=0; slope=0
for lab,(d,J) in cells.items():
    g=G[lab].subs(k,k0); r=J-d*g
    assert expand(dot(J)-d*(2*g.dot(J)-d*dot(g))-dot(r))==0
    assert r.subs(pt)==zeros(3,1)
    eqs+=list(r)
    # Independently recover every displayed scalar constant from affine numerators.
    d0=d.subs({x:0,y:0,z:0}); w=d0/(6*vol); n=-J.diff(u)/d0
    a=J.subs(dict.fromkeys(X,0))/d0
    rho=cancel((a-g).dot(n)/dot(n))
    assert clean(g-a+rho*n)==zeros(3,1)
    s=d/d0; m=u-a.dot(p)
    assert expand(s+n.dot(p)-1)==0 and clean(J-d*a+d0*m*n)==zeros(3,1)
    assert w**2*dot(n)>=Q(1,4)
    print(lab,'w',w,'n',list(n),'a',list(a),'norm^2',dot(n),'r',rho,'s*',s.subs(pt),'G',list(g))
    # Half derivative of the normalized energy in u.
    assert cancel(diff(dot(J)/(6*vol*d),u)/2-w*(dot(n)*m/s-a.dot(n)))==0
    stiffness+=dot(J.diff(u))/(6*vol*d)
    slope+=J.subs(u,0).dot(J.diff(u))/(6*vol*d)
assert linsolve(eqs,X)=={tuple(optimum)}
# d is bounded by 6V. Thus convergence to the lower value makes all affine residuals tend to 0.
print('affine equations for all limiting pairs have rank',M(eqs).jacobian(X).rank(),'solution',linsolve(eqs,X))
path={i:(1-t)*pt[i] for i in [x,y,z]}
for d,J in cells.values():assert d.subs(path).subs(t,1)>0 and d.subs(pt)>=0
harm=cancel(-slope.subs(path)/stiffness.subs(path))
trial=(1-t)*pt[u]+t/2
D=energy(path)
trial_gap=factor(D.subs(u,trial)-best)
opt_gap=factor(D.subs(u,harm)-best)
assert cancel(D-D.subs(u,harm)-stiffness.subs(path)*(u-harm)**2)==0
assert harm.subs(t,1)==Q(51,104) and harm.subs(t,0)==pt[u]
assert limit(opt_gap/t,t,0)==Q(782,585)
assert trial_gap.subs(t,1)==Q(282,65)
print('actual minimizing height along the ray',factor(harm),'reduced gap',opt_gap,'trial gap',trial_gap)
for k0,P in [('positive gap',opt_gap),('trial dominates',trial_gap-opt_gap),('linear bound',Q(282,65)*t-trial_gap)]:
    # t=1/(1+a) sends a>=0 onto (0,1]. Nonnegative coefficients prove signs throughout.
    a=symbols('a')
    n,d=cancel(P.subs(t,1/(1+a))).as_numer_denom()
    if d.subs(a,0)<0:n,d=-n,-d
    assert d.subs(a,0)>0 and all(b>=0 for b in Poly(d,a).all_coeffs()+Poly(n,a).all_coeffs())
    if k0=='positive gap':assert n.subs(a,0)>0
    print(k0,'certified for the entire interval')
# Check every boundary stratum, including multiply collapsed chords.
def at(keys,coeff):
    point=sum((w*V[i] for i,w in zip(keys,coeff)),zeros(3,1))
    val=sum(w*h[i] for i,w in zip(keys,coeff))
    return dict(zip(X,[*point,val]))
for keys in [*V,*edges,*cells]:
    loc=at(keys,[Q(1,len(keys))]*len(keys))
    flat={lab for lab,(d,J) in cells.items() if d.subs(loc)==0}
    assert flat=={lab for lab in cells if set(keys)<=set(lab)}
    assert energy(loc)>best
    for lab in flat:
        d,J=cells[lab]
        assert J.subs(loc)==zeros(3,1) and J.subs({**loc,u:loc[u]+1})!=zeros(3,1)
print('trace and incompatible heights tested on all 5+9+6 boundary strata')
C=at('C',[1])
assert energy(C)==34 and energy({**C,u:1},True)==Q(34,3)<best
print('delete-only C countercontrol:',energy(C),energy({**C,u:1},True))
# A true relative-facet countercontrol avoids coincidence with a prescribed vertex.
for lab in cells:
    loc=at(lab,[Q(1,3)]*3)
    q=energy({i:loc[i] for i in [x,y,z]},True)
    v,=solve(diff(q,u),u)
    print('centroid',lab,'trace',loc[u],energy(loc),'unconstrained value/energy',v,q.subs(u,v))
# The standard lower-semicontinuous extension is not an arbitrary-path limit.
bad=cancel(D.subs(u,trial+t**Q(1,2))-best)
exc=limit(bad,t,0,dir='+')
assert exc==Q(256,9)
print('same limiting pair, extra sqrt(t) lift perturbation costs',exc,'in the limit')
print('PASS')
