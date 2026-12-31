"""Exact independent audit of the embedded graph, all labelled switches and class.
No third-party imports. Vertices here are zero-based, exactly as in Lean.
"""
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
import hashlib

ROOT = Path(__file__).resolve().parent
N = 68
V = set(range(N))
B = [0,67,2,3,4]
raw = (ROOT/'prior'/'witness67.txt').read_bytes()
assert hashlib.sha256(raw).hexdigest() == '8bf9ac4fa23047012639febfc81db2e09ba64ca20ef9dc56e9b6d901e0379a2c'
rows = [s.split() for s in raw.decode().splitlines()]
E0 = {(int(t[1])-1,int(t[2])-1) for t in rows if t[0]=='E' and t[1]!='0'}
old = next(tuple(ord(x)-97 for x in t[3]) for t in rows if t[:2]==['C','0'])
seed = old + (2,3)
E = E0 | {(0,66),(1,66),(2,66),(0,67),(2,67),(66,67)}
assert len(E)==3*N-8 and all(0<=i<j<N for i,j in E)
A = [{j for j in V if (min(i,j),max(i,j)) in E} for i in V]
def cycle_edges(b):
    return [tuple(sorted((u,v))) for u,v in zip(b,b[1:]+b[:1])]
def shell():
    """Peel only ears and boundary edges exposing an interior vertex."""
    f = {t for t in combinations(range(N),3) if all(e in E for e in combinations(t,2))}
    assert len(f)==2*N-7
    assert Counter(e for t in f for e in combinations(t,2)) + Counter(cycle_edges(B)) == Counter({e:2 for e in E})
    b=B[:]; steps=[]
    while len(f)>1:
        for k in range(len(b)):
            a,c=b[k],b[(k+1)%len(b)]
            tri, = [t for t in f if a in t and c in t]
            x, = set(tri)-{a,c}
            if x not in b:
                steps.append(('cap',a,x,c)); f.remove(tri)
                b.insert(k+1,x)
                break
        else:
            for k in range(len(b)):
                a,x,c=b[k-1],b[k],b[(k+1)%len(b)]
                tri=tuple(sorted((a,x,c)))
                if tri in f:
                    steps.append(('new',a,x,c)); f.remove(tri)
                    b.remove(x)
                    break
            else: raise AssertionError('unpeelable')
    assert set(f.pop())==set(b)
    start = b[:]; used=set(b); edges=set(cycle_edges(b)); program=[]
    for kind,a,x,c in reversed(steps):
        i=b.index(a); b=b[i:]+b[:i]
        if kind=='new':
            assert x not in used and b[:2]==[a,c]
            used.add(x); edges.update([tuple(sorted((a,x))),tuple(sorted((x,c)))])
            b.insert(1,x)
        else:
            assert len(b)>=4 and b[:3]==[a,x,c] and tuple(sorted((a,c))) not in edges
            edges.add(tuple(sorted((a,c)))); b.pop(1)
        program.append((kind,i,x))
    k=b.index(B[0]); assert b[k:]+b[:k]==B and used==V and edges==E
    return start,program,k

def proper(c):
    return len(c)==N and set(c)<=set(range(4)) and all(c[i]!=c[j] for i,j in E)
def full(c):
    return len({c[i] for i in B})==4
def switches(c):
    for a,b in combinations(range(4),2):
        left={i for i in range(len(c)) if c[i] in (a,b)}
        while left:
            v=min(left); left.remove(v)
            part=[v]
            for u in part:
                new=A[u]&left; left.difference_update(new); part.extend(sorted(new))
            z=list(c)
            for u in part: z[u]=a+b-z[u]
            yield (a,b,tuple(sorted(part))),tuple(z)
def enum():
    states=[seed]; pos={seed:0}; arcs=[]; parent=[0]
    for i,c in enumerate(states):
        assert proper(c)
        row={}
        for tag,z in switches(c):
            assert proper(z) and z!=c
            if z not in pos:
                pos[z]=len(states);states.append(z);parent.append(i)
            j=pos[z]; assert j not in row
            row[j]=tag
        arcs.append(row)
    for i,row in enumerate(arcs):
        for j,tag in row.items(): assert arcs[j][i]==tag
    assert all(parent[i]<i and i in arcs[parent[i]] for i in range(1,len(states)))
    return states,arcs,parent
def mask(s): return sum(1<<i for i in s)
def masks(c): return tuple(mask(i for i in V if c[i]==k) for k in range(4))
def check_original(states):
    old_list=[old]; seen={old}
    for c in old_list:
        assert all(c[i]!=c[j] for i,j in E0) and len(set(c[:5]))==4
        for _,z in switches(c):
            if z not in seen: seen.add(z); old_list.append(z)
    assert seen=={c[:66] for c in states}
    types=[sum(c[i]==c[(i+2)%5] for c in seen) for i in range(5)]
    assert len(seen)==480 and types==[96]*5
    extended={c+(x,y) for c in seen for x in range(4) for y in range(4) if proper(c+(x,y))}
    assert extended==set(states)
    print('Old labelled class, repeat frequencies, all proper extensions',len(seen),types,len(extended))
def examine():
    start,program,k=shell()
    print('Vertices, edges, internal triangles',N,len(E),len(program)+1)
    print('Shell from',start,'new and cap counts',dict(Counter(step[0] for step in program)),'last rotation',k,'boundary',B)
    print('Seed',''.join(map(str,seed)),'boundary',tuple(seed[i] for i in B))
    assert not full(seed)
    states,arcs,parent=enum()
    nf={i for i,c in enumerate(states) if not full(c)}
    e={i:len(set(a)&nf) for i,a in enumerate(arcs) if i not in nf}
    F=Counter(e.values())
    print('Labelled vertices, non-full, full',len(states),len(nf),len(e))
    print('Directed moves, degrees',sum(map(len,arcs)),sorted(Counter(map(len,arcs)).items()))
    print('F0 F2 F4',F[0],F[2],F[4],'slack',F[2]+4*F[4]-2*F[0])
    print('Distinct pair masks',len({x|y for c in states for x,y in combinations(masks(c),2)}))
    print('Exit moves',sum(e.values()),'projected old states',len(set(x[:66] for x in states)))
    print('Counts by old endpoint equality, new apex color unchanged, exit (-1 if non-full)')
    print(sorted(Counter((c[0]==c[2],c[1]==c[67],e.get(i,-1)) for i,c in enumerate(states)).items()))
    assert (len(states),len(nf),F)==(768,192,{0:384,2:192})
    check_original(states)
    return states,arcs,parent
if __name__=='__main__':
    examine()
