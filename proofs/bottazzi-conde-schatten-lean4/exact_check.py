"""Independent rational arithmetic cross-check of the fixed 3 by 3 pair.

The argument from positive functional calculus to the trace norm is in
Solution_Full.lean. This script just checks its numerical certificate.
"""
from fractions import Fraction as Q

def mat(*rows):
    return tuple(tuple(map(Q, row)) for row in rows)

def adj(A):
    return tuple(zip(*A))

def mul(A, B):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in adj(B)) for row in A)

def power(A, n):
    out = identity
    for _ in range(n):
        out = mul(out, A)
    return out

def diag(a,b,c):
    return mat([a,0,0], [0,b,0], [0,0,c])

def mean(A, B):
    return tuple(tuple((x+y)/2 for x,y in zip(row,col)) for row,col in zip(A,B))

identity=diag(1,1,1)
P=mat([1,0,0],[0,0,1],[0,1,0])
L=1024
H=Q(16384)+Q(1,2)
K=Q(16384)+Q(1025,272)
X=lambda z: mat([0,1,0],[0,0,L],[1,z,0])
assert mean(X(Q(15,4)), X(-Q(15,4)))==X(0)
for sig in [1,-1]:
    z=sig*Q(15,4)
    R=mat([1,-sig*4,0],[sig*4,1,0],[0,0,1])
    Ri=mul(diag(Q(1,17),Q(1,17),1),adj(R))
    S=mul(P,R)
    Si=mul(Ri,P)
    gram=diag(16,Q(1,16),L**2)
    powered=diag(8,Q(1,8),32768)
    assert power(gram,3)==power(powered,4)
    roots=[]
    for Y,V,W in [(X(z),R,Ri),(adj(X(z)),S,Si)]:
        G=mul(adj(Y),Y)
        assert mul(V,W)==identity and mul(G,V)==mul(V,gram)
        root=mul(mul(V,powered),W)
        assert power(root,4)==power(G,3)
        roots.append(root)
    assert roots[0]==mat([Q(10,17),sig*Q(63,34),0],
                         [sig*Q(63,34),Q(1025,136),0],[0,0,32768])
    b=sig*Q(63,68)
    assert mean(*roots)==mat([Q(10,17),b,b],[b,K,0],[b,0,K])
assert mul(adj(X(0)),X(0))==diag(1,1,L**2)
assert mul(X(0),adj(X(0)))==diag(1,L**2,1)
assert mean(diag(1,1,32768),diag(1,32768,1))==diag(1,H,H)
assert Q(10,17)**2 < Q(3,4)**3 and K > H > 25**3
gap=Q(1,4)-Q(4,75)*(K-H)
assert gap==Q(193,2550)>Q(3,40)
print("Both Gram factorizations, fourth powers, means and rational comparisons passed.")
print("Midpoint gap exceeds",gap,"and triangle excess exceeds",2*gap,"> 3/20.")
