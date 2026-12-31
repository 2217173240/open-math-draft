"""Replay the finite proof using only the printed TeX, with no other data file."""
import re
from itertools import combinations
from pathlib import Path
from collections import Counter
text=Path(__file__).with_name('charge.tex').read_text()
tokens=text.split(r'\begin{verbatim}')[1].split(r'\end{verbatim}')[0].split()
ring=[32,3,4]
verts=set(ring)
edges={frozenset(p) for p in combinations(ring,2)}
for token in tokens:
    k,*z=map(int,token.split('/'))
    assert 0<=k<len(ring)
    ring=ring[k:]+ring[:k]
    if z:
        v,=z
        assert v not in verts
        verts.add(v)
        edges.update(frozenset((u,v)) for u in ring[:2])
        ring.insert(1,v)
    else:
        pair=frozenset((ring[0],ring[2]))
        assert len(ring)>=4 and pair not in edges
        edges.add(pair)
        ring.pop(1)
assert len(tokens)==128 and len(edges)==196 and verts==set(range(68)) and ring==[0,67,2,3,4]
nb={i:set().union(*(e-{i} for e in edges if i in e)) for i in verts}
rows=[]
for line in text.splitlines():
    if re.match(r'^\s*\d+ & \\texttt{[0-9a-f]{34}}',line):
        i,word,exit_count,deg,*cols=line.strip().removesuffix(r'\\').strip().split(' & ')
        assert int(i)==len(rows) and len(cols)==6
        f=tuple(v for digit in word[8:-1] for v in divmod(int(digit,16),4))
        assert list(dict.fromkeys(f))==[0,1,2,3] and len(f)==68
        assert all(f[u]!=f[v] for u,v in edges)
        rows.append((f,exit_count,int(deg),cols))
pos={t[0]:i for i,t in enumerate(rows)}
assert len(pos)==len(rows)==32
def full(f):
    return len({f[i] for i in ring})==4
counts=Counter()
total=0
for i,(f,e,d,cols) in enumerate(rows):
    moves=set(); destinations=set()
    for (a,b),cell in zip(combinations(range(4),2),cols):
        L={v for v in verts if f[v] in (a,b)}
        targets=[]
        while L:
            S={min(L)}
            while True:
                T=S|(L&set().union(*(nb[v] for v in S)))
                if T==S:break
                S=T
            L-=S
            g=tuple(a+b-c if v in S else c for v,c in enumerate(f))
            assert g not in moves and g!=f
            moves.add(g)
            labels=list(dict.fromkeys(g))
            targets.append(pos[tuple(labels.index(c) for c in g)])
        assert targets==([i] if cell==r'$\cdot$' else [int(cell)]*2)
        destinations.update(targets)
    assert len(moves)==d and (i==0 or min(destinations)<i)
    assert e==(str(sum(not full(g) for g in moves)) if full(f) else '--')
    counts[e]+=24; total+=24*d
assert counts=={'--':192,'0':384,'2':192} and total==6720
print('TeX-only replay confirms 129 triangles, 32 complete orbit rows, 6720 directed labelled moves and slack -576.')
