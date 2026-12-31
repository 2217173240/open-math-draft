"""Exact checks of the two bookkeeping identities. No input to Lean."""
from collections import Counter
from itertools import product

targets = 0
for n in range(2, 42):
    for k in range(1, n):
        P = set(range(k+1))
        for s in range(n):
            b,j = divmod((sum(P)-s)%n,k)
            Z = {(p-b)%n for p in P-{j}}
            assert len(Z)==k and sum(Z)%n==s
            targets += 1

# Distinct rows are not assumed. Partition matched cells by occurrence
# into bank, rounded matching, and remainder. The bank uses distinct labels.
splits = 0
repeats = 0
for n in range(4, 9):
    Y = [0,1,2]
    for X in product(range(n),repeat=3):
        Z = [(a+b)%n for a,b in zip(X,Y)]
        if len(set(Z))!=3:
            continue
        for parts in product(range(3),repeat=3):
            def sub(L,j):
                return Counter(v for i,v in enumerate(L) if parts[i]==j)
            if max(sub(X,0).values(),default=0)>1:
                continue
            rem = [Counter(L)-sub(L,0)-sub(L,1) for L in (X,Y,Z)]
            assert all(bag == sub(L,2) for bag,L in zip(rem,(X,Y,Z)))
            assert len({sum(bag.values()) for bag in rem})==1
            a,b,c = (sum(bag.elements()) for bag in rem)
            assert (a+b-c)%n==0
            repeats += bool(sub(X,0) & rem[0])
            splits += 1
print(targets, 'punctured-interval target sums, all sizes, 2 through 41.')
print(splits, 'charge-preserving partitions, including',repeats,'with a repeated label across bank and remainder.')
