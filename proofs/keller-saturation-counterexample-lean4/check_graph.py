#!/usr/bin/env python3
"""Build the graph without using the supplied rows. Only the standard library is needed."""
from itertools import combinations, product
from pathlib import Path
from json import loads
import re

here = Path(__file__).resolve().parent
order = list(range(16))
u = [0, 3, 4, 5, 6]
w = [7, 8, 11, 12, 13]
C, T = 14, 15
L, R = {0, 1, 2}, {8, 9, 10}
base = {i: set() for i in u+w+[C,T]}

def connect(i,j):
    assert i != j
    base[i].add(j)
    base[j].add(i)

for i in range(5):
    connect(u[i], u[(i+1)%5])
    connect(w[i], u[i-1])
    connect(w[i], u[(i+1)%5])
    connect(w[i], C)
base[0].remove(8)
base[8].remove(0)
for i in [3,6,8]: connect(T,i)
project = [0 if i in L else 8 if i in R else i for i in order]
G = [{j for j in order if project[j] in base[project[i]]} for i in order]
assert all(i not in G[i] and all(i in G[j] for j in G[i]) for i in order)
rows = [sorted(s) for s in G]
bits = ''.join(str(int(j in G[i])) for i in order for j in range(i))
assert len(bits)==120
g6 = chr(63+len(G))+''.join(chr(63+int(bits[i:i+6],2)) for i in range(0,len(bits),6))
source = here / 'verification/graph.txt'
if source.is_file():
    external = loads(source.read_text())
    assert rows == external['rows'] and g6 == external['graph6']
    print('Supplied graph6 and rows agree.')
assert g6 == 'OFCNGcGA?OA_A_x??Nwdo'
masks = [sum(1<<j for j in s) for s in G]
print('Graph6',g6,'\nMasks',masks)
if (here/'Solution_Full.lean').is_file():
    m = re.search(r'def masks .*?:= \[([0-9,\s]+)\]', (here/'Solution_Full.lean').read_text())
    assert m and [int(i) for i in m[1].split(',')] == masks
    print('Lean masks agree.')
pairs=list(combinations(order,2))
edges=[(i,j) for i,j in pairs if j in G[i]]
assert len(edges)==34 and all(not G[i]&G[j] for i,j in edges)
assert min(map(len,G))==3
comp=[set(order)-s-{i} for i,s in enumerate(G)]
assert all(i in comp[j] or comp[i]&comp[j] for i,j in pairs)
print('Triangle-free, complement has diameter two, vertices',len(G),'edges',len(edges))
print('Degrees',[len(s) for s in G])

def colorings():
    # Restricted growth strings enumerate exactly once up to permuting the colors.
    v=[-1]*16
    queue=sorted(order,key=lambda i:-len(G[i]))
    def visit(k,maximum):
        if k==len(queue):
            yield tuple(v)
            return
        i=queue[k]
        seen={v[j] for j in G[i]}
        for a in range(min(3,maximum+2)):
            if a not in seen:
                v[i]=a
                yield from visit(k+1,max(maximum,a))
                v[i]=-1
    yield from visit(0,-1)

colors=list(colorings())
assert colors
print('3-colorings modulo color names',len(colors),'example',colors[0])
far={(i,j) for i,j in product(order,repeat=2) if i!=j and j not in G[i] and not G[i]&G[j]}
cross=set(product(L,R))|set(product(R,L))
assert far == cross|{(13,15),(15,13)}
assert all(v[i]==v[j] for i,j in far for v in colors)
print('Missing edges',len(pairs)-len(edges),'common-neighbor blocks',len(pairs)-len(edges)-len(far)//2,'color blocks',len(far)//2)
admissible={(i,j) for i,j in far if len(G[i])==3}
assert admissible==cross and len(admissible)==18
for i,j in sorted(admissible):
    siblings={b for b in order if (i,b) in far and b!=j}
    assert len(siblings)==2 and all(len(G[b])==3 and G[b]==G[j] for b in siblings)
    assert all(G[y]&G[j] for y in G[i])
    print('pair',i,j,'other far',sorted(siblings),'only slots',sorted(G[j]))
print('All checks passed.')
