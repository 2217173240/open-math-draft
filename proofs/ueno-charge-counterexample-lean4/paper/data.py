"""Compute the small printed certificate directly, independently of the Lean tables."""
import sys
from pathlib import Path
from itertools import combinations
from collections import Counter
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from witness import seed, shell, E, B, N, proper, full, enum

def norm(c):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in c)
def encode(c):
    return ''.join('%x'%(4*x+y) for x,y in zip(c[::2],c[1::2]))
def decode(s):
    return tuple(x for h in s for x in divmod(int(h,16),4))

def neighbors(c,with_pair=False):
    # independent union-find by complete edge scan
    for x,y in combinations(range(4),2):
        parent={v:v for v,k in enumerate(c) if k in (x,y)}
        def root(v):
            while v!=parent[v]:
                v=parent[v]
            return v
        for v,w in sorted(E):
            if v in parent and w in parent:
                parent[root(v)]=root(w)
        for t in sorted(set(map(root,parent)),key=lambda t:min(v for v in parent if root(v)==t)):
            dest=tuple((x+y-k if i in parent and root(i)==t else k) for i,k in enumerate(c))
            yield ((x,y),dest) if with_pair else dest

def tables():
    seq=[norm(seed)]; idx={seq[0]:0}; records=[]; degrees=Counter(); total=0
    for i,c in enumerate(seq):
        assert c==norm(c) and proper(c) and decode(encode(c))==c
        ns=list(neighbors(c))
        assert len(ns)==len(set(ns)) and all(proper(d) for d in ns)
        dest=[]
        for d in ns:
            d=norm(d)
            if d not in idx:idx[d]=len(seq);seq.append(d)
            dest.append(idx[d])
        degrees[len(ns)]+=24; total+=24*len(ns)
        assert not i or min(dest)<i
        e=sum(not full(d) for d in ns) if full(c) else None
        cols=[]
        for p in combinations(range(4),2):
            rr=[idx[norm(z)] for pair,z in neighbors(c,True) if pair==p]
            if rr==[i]: cols.append(r'$\cdot$')
            else:
                assert len(rr)==2 and rr[0]==rr[1]!=i
                cols.append(str(rr[0]))
        records.append((i,encode(c),e,len(ns),cols))
    labelled,arcs,_=enum()
    assert set(map(norm,labelled))==set(seq)
    assert all(set(neighbors(c))=={labelled[j] for j in arcs[i]} for i,c in enumerate(labelled))
    assert Counter(t[2] for t in records)=={0:16,2:8,None:8}
    assert total==6720
    assert sum(1 for t in records if t[2] is not None)==24
    printed=[]
    for i,code,e,d,dest in records:
        if i%4==0 and i:printed.append(r'\addlinespace[2.5pt]')
        printed.append('%2d & \\texttt{%s} & %s & %d & %s \\\\'%(i,code,'--' if e is None else e,d,' & '.join(dest)))
    start,steps,k=shell()
    assert start==[32,3,4] and k==0
    program=['%d/%d'%(r,x) if op=='new' else '%d'%r for op,r,x in steps]
    lines=[' '.join('%4s'%t for t in program[j:j+16]) for j in range(0,len(program),16)]
    print('32 representatives. Checked every printed move by edge-scan union-find and compared all 6720 labelled moves.')
    return '\n'.join(lines),'\n'.join(printed)

if __name__=='__main__':
    program,rows=tables()
    src=(here/'article.in').read_text().replace('%SHELL%',program).replace('%ROWS%',rows)
    out=here/'charge.tex'
    if '--check' in sys.argv:
        assert src==out.read_text()
        print('Self-contained paper agrees with certificate.')
    else: out.write_text(src)
