"""Build the self-contained Lean file from the input witness and proof templates."""
from witness import ROOT, N, V, A, E, B, enum, masks, shell, mask
import sys

def pack(w,xs):
    assert all(0<=i<1<<w for i in xs)
    return hex(sum(x<<(w*i) for i,x in enumerate(xs)))
def grouping(items,build,w):
    return '[\n    '+',\n    '.join(', '.join(map(build,items[i:i+w])) for i in range(0,len(items),w))+']'
def dictionary(xs):
    for p in range(len(xs),10000):
        if len(set(x%p for x in xs))==len(xs):
            tab=[0]*p
            for i,x in enumerate(xs):tab[x%p]=i
            return p,pack(7,tab)
    raise AssertionError
def two_level(xs):
    for p in range(503,1100):
        groups=[[] for _ in range(p)]
        for i,z in enumerate(xs):groups[z%p].append((i,z%1031))
        delta=[0]*p
        slots=[None]*1024
        for b in sorted(range(p),key=lambda j:-len(groups[j])):
            if not groups[b]:break
            for k in range(1024):
                probes=[(x+k)%1024 for _,x in groups[b]]
                if len(set(probes))==len(probes) and all(slots[v] is None for v in probes):
                    delta[b]=k
                    for v,(i,_) in zip(probes,groups[b]):slots[v]=i
                    break
            else:break
        if sum(x is not None for x in slots)==len(xs):
            return p,pack(10,delta),pack(10,[x or 0 for x in slots])
    raise AssertionError
def data():
    start,program,k=shell()
    assert k==0 and start==[32,3,4]
    b=start[:]
    es=[(b[0],b[1]),(b[1],b[2]),(b[2],b[0])]
    for op,k,x in program:
        b=b[k:]+b[:k]
        if op=='new':
            es=[(b[0],x),(x,b[1])]+es; b.insert(1,x)
        else:
            es=[(b[0],b[2])]+es; assert x==b.pop(1)
    assert b==B and {tuple(sorted(e)) for e in es}==E
    shell_code=grouping(program,lambda row:('.add %d %d'%(row[1],row[2])) if row[0]=='new' else ('.cap %d'%row[1]),7)
    edges=grouping(es,lambda e:'(%d,%d)'%e,10)
    states,arcs,parent=enum()
    cols=[masks(c) for c in states]
    singles=sorted(set(x for c in cols for x in c))
    sd={v:i for i,v in enumerate(singles)}
    parts={}
    for c,row in zip(cols,arcs):
        d={}
        for i,j,s in row.values(): d.setdefault(c[i]|c[j],[]).append(mask(s))
        assert len(d)==6
        for v,l in d.items():
            assert len(l) in (1,2) and sorted(l)==parts.setdefault(v,sorted(l))
    unions=sorted(parts)
    assert (len(singles),len(unions),len(states))==(50,108,768)
    smod,stable=dictionary(singles)
    umod,utable=dictionary(unions)
    hashes=[a+13*b+113*c+977*d for a,b,c,d in cols]
    assert len(set(hashes))==len(hashes)
    hmod,salt,slots=two_level(hashes)
    pieces=pack(68,[0 if len(parts[u])==1 else parts[u][0] for u in unions])
    rows=grouping(list(range(68)),lambda i:'(%d,%d)'%(i,mask(A[i])),4)
    full=[len({c[i] for i in B})==4 for c in states]
    tags=pack(3,[1+sum(not full[j] for j in row) if full[i] else 0 for i,row in enumerate(arcs)])
    fields=['pick 6 '+pack(6,[sd[c[k]] for c in cols])+' i' for k in range(4)]
    return f'''
/- Finite data. Every row of every lookup used in the proof is checked.
   Each packed table has index zero in its least significant field. -/
private def shell : List Op := {shell_code}

private def initial : Disk := ⟨[32,3,4],vertices [32,3,4],[(32,3),(3,4),(4,32)]⟩

/-- The resulting 68-vertex disk, with its ordered outer face. -/
def graph : Disk := ⟨[0,67,2,3,4], 2^68 - 1,
  {edges}⟩

private theorem construction : build shell initial = some graph := by decide +kernel

theorem graph_triangulated : Triangulated graph :=
  build_ok (.triangle 32 3 4 (by decide) (by decide) (by decide)) construction

private def pick (width table i : Nat) : Nat := (table >>> (width*i)) &&& (2^width-1)

private def matrix : List (Nat × Nat) := {rows}
private def tag : Nat → Nat := pick 3 {tags}
private def single : Nat → Nat := pick 68 {pack(68,singles)}
private def singleIndex (s : Nat) := pick 7 {stable} (s % {smod})
private def joint : Nat → Nat := pick 68 {pack(68,unions)}
private def jointIndex (s : Nat) := pick 7 {utable} (s % {umod})

private def pieces (m : Nat) : List Nat :=
  let t := pick 68 {pieces} (jointIndex m)
  if t == 0 then [m] else [t, m ^^^ t]

private def row (i : Nat) : Coloring :=
  ⟨single ({fields[0]}),
   single ({fields[1]}),
   single ({fields[2]}),
   single ({fields[3]})⟩

private def parent : Nat → Nat := pick 10 {pack(10,parent)}
private def idx (f : Coloring) : Nat :=
  let h := f.a + 13*f.b + 113*f.c + 977*f.d
  let off := pick 10 {salt} (h % {hmod})
  pick 10 {slots} ((h % 1031 + off) % 1024)

/-- The non-full starting coloring, with colors 0,1,2,3 in that order. -/
def seed : Coloring := ⟨{','.join(map(str,cols[0]))}⟩
private theorem seed_eq : row 0 = seed := by decide +kernel
'''
def chunks(name,pred,n,step):
    ret=[f'private def {name}Test (i : Nat) := {pred}']
    for stop in range(step,n+step,step):
        start=stop-step; stop=min(stop,n)
        ret.append(f'private theorem {name}{stop} : Through {name}Test {stop} :=\n  extendThrough (b := {start}) (k := {stop-start}) '+
            (f'{name}{start}' if start else '(throughZero _)')+' (by decide +kernel)')
    return '\n'.join(ret)+'\n'
def source():
    return (ROOT/'src/definitions.lean.in').read_text()+data()+(ROOT/'src/proof.lean.in').read_text()+\
      chunks('joint','partsOK fast (joint i) (pieces (joint i))',108,6)+\
      chunks('entry','rowCheck i',768,24)+(ROOT/'src/conclusion.lean.in').read_text()
if __name__=='__main__':
    path=ROOT/'Solution_Full.lean'
    if '--check' in sys.argv:
        assert path.read_text()==source()
        print('Lean source agrees with regenerated data and proof text.')
    else:
        path.write_text(source())
