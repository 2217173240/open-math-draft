"""Check local generation at prime powers by BFS, with modulus sharing group order.
No use of Lean output, or division by the order of a finite group."""
from collections import deque
from math import prod,gcd
def local(q,h):
    m=q**h
    def mul(X,Y):
        a,b,c,d=X;e,f,g,i=Y
        return ((a*e+b*g)%m,(a*f+b*i)%m,(c*e+d*g)%m,(c*f+d*i)%m)
    def inv(X):a,b,c,d=X;return (d,-b%m,-c%m,a)
    # g=U(s)L(c)U(t) with unit c. Undo its diagonal by two upper shifts.
    c=m-1 if m==2 else next(i for i in range(2,m) if gcd(i,m)==1)
    U=lambda t:(1,t%m,0,1)
    g=mul(mul(U(7),(1,0,c,1)),U(11))
    turn=mul(mul(U(-g[0]*pow(c,-1,m)),g),U(-g[3]*pow(c,-1,m)))
    assert turn==(0,-pow(c,-1,m)%m,c,0)
    low=mul(mul(turn,U(1)),inv(turn))
    assert low==(1,0,-c*c%m,1)
    # g may carry other local components or orientation, which cancel in gUg^-1.
    seen={U(0)};todo=deque(seen)
    while todo:
        x=todo.popleft()
        for mat in (U(1),low):
            y=mul(x,mat)
            if y not in seen:todo.append(y);seen.add(y)
    assert len(seen)==q**(3*h-2)*(q*q-1)
    return len(seen)
for p,k,facts in [(5,22,[(2,4),(3,1),(11,1)]),(7,29,[(2,3),(3,1),(29,1)]),(11,23,[(2,3),(3,1),(23,1)])]:
    N=24*k
    assert prod(q**h for q,h in facts)==N and gcd(p,N)==1
    sizes=[local(q,h) for q,h in facts]
    assert prod(sizes)%p==0
    # CRT lifting of the single upper shift at every component.
    for q,h in facts:
        m=q**h;x=N//m*pow(N//m,-1,m)
        assert x%m==1 and x%(N//m)==0
        assert pow(q,12,p)!=0
    assert pow(p,12,p)==0
    print('p,k,N',p,k,N,'local group sizes',sizes,'total divisible by p',prod(sizes))
