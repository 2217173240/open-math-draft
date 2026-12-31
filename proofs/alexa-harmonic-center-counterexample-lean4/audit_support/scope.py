"""Stress-test the scope of the fixed triangulation hypothesis, with an actual d+2 square pyramid.
Compute the implicit derivative of the strict interior minimizer as its top vertex moves.
This is a check of scope, not part of the submitted Lean development.
"""
from sympy import Matrix as M, Rational as Q, Symbol, symbols, zeros, diff, cancel, expand, hessian
x,y,z,u,r=symbols('x y z u r')
p=[x,y,z,u]
v=[(1,1,0),(-1,1,0),(-1,-1,0),(1,-1,0),(r,0,Q(3,4))]
h=[1,-1,1,-1,0]
sides=[(i,(i+1)%4,4) for i in range(4)]
sol=[]
for diagonal,base,sign in [('02',[(0,1,2),(0,2,3)],1),('13',[(1,2,3),(1,3,0)],-1)]:
    # At r=0 symmetry points at x=y=0. Derive the optimal height and position on that axis.
    terms=[]; ds=[]
    for f in base+sides:
        B=M([[*v[i],1] for i in f]+[[x,y,z,1]])
        d=B.det().expand()
        if d.subs({r:0,x:0,y:0,z:Q(1,3)})<0:d=-d
        J=B.adjugate()*M([h[i] for i in f]+[u])
        ds.append(d)
        terms.append(J[:3,:].dot(J[:3,:])/(6*d))
    assert expand(sum(ds))==6
    E=sum(terms)
    axis=E.subs({r:0,x:0,y:0})
    assert cancel(axis-(1+Q(4,3)*z+Q(4,3)*(u-sign)**2/z+Q(25,12)*u*u/(Q(3,4)-z)))==0
    v0=sign*Q(4,9)
    loc={x:0,y:0,z:Q(1,3),u:v0,r:0}
    assert all(d.subs(loc)>0 for d in ds)
    grad=M([diff(E,q) for q in p])
    assert grad.subs(loc)==zeros(4,1)
    A=grad.jacobian(p).subs(loc)
    assert all(A[:j,:j].det()>0 for j in range(1,5))
    dr=-A.inv()*grad.diff(r).subs(loc)
    sol.append(dr)
    print(diagonal,'stationary pair at r=0',list(loc.values())[:4],'energy',E.subs(loc),'Hessian',A,'derivative',list(dr))
    # Both bottom slacks vanish on the whole bottom plane, even beyond the triangle.
    # At vertex 0 the BD diagonal omits that vertex from one base.
    traces=[]
    for f in base:
        mat=M([[v[i][0],v[i][1],1] for i in f])
        traces.append((M([[1,1,1]])*mat.inv()*M([h[i] for i in f]))[0])
    print('two bottom affine traces at vertex (1,1,0)',traces)
    assert (traces[0]==traces[1])==(diagonal=='02')
assert sol[0][:3,:]!=sol[1][:3,:]
print('Different spatial derivatives. By the implicit function theorem and convexity, the choice can change the center. PASS')
