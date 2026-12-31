from itertools import permutations, accumulate
from math import prod, factorial

for p in (2,3,4):
    n=2*p
    z=[(-1)**i*(2*i+1) for i in range(n)]
    D=0
    Q=[0]*n
    P=[0]*n
    for a in permutations(range(n)):
        sign=(-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
        s=[0,*accumulate(z[i] for i in reversed(a))][:-1]
        D+=sign*prod(s[1:])**p
        for k in range(1,n):
            Q[k]+=sign*(prod(s[1:k+1])*prod(x-s[k] for x in s[k+1:]))**p
        t=[0,*accumulate(i-p for i in reversed(a))][:-1]
        if min(t)>=0:
            w=sign*prod(factorial(x+p)//factorial(x) for x in t[1:])
            for k,x in enumerate(t):
                if x==0: P[k]+=w
    V=prod(y-x for i,x in enumerate(z) for y in z[i+1:])
    W=prod(map(factorial, range(n)))
    assert D*W==P[0]*V and D!=0
    for k in range(1,n):
        e=(-1)**((k+(p%2==0))//2)
        assert Q[k]==e*D and P[k]==e*P[0]
    print(f'{p=} {D=} {Q[1:]=} P={[x//W for x in P]}')
