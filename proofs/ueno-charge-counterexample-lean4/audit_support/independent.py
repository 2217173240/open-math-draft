"""Run with python3 -B independent.py in audit_support. Stdlib, no solver imports.
Start from the literal graph, seed and boundary only. Discover the component,
then compare it with the packed Lean certificate, manuscript and archive.
"""
from pathlib import Path
from itertools import combinations,product,permutations
from collections import Counter,defaultdict,deque
from fractions import Fraction as Q
from math import lcm
from hashlib import sha256
import re
assert __debug__
lean=Path('../Solution_Full.lean').read_text()
article=Path('../paper/charge.tex').read_text()
def section(x,start,end):return x.split(start,1)[1].split(end,1)[0]
def ints(s):return tuple(map(int,re.findall('[0-9]+',s)))
def edge(u,v):return min(u,v),max(u,v)
def arcs(r):return list(zip(r,r[1:]+r[:1]))
def mask(values):return sum(1<<i for i in values)
def frommasks(f,n):
    assert sum(f)==(1<<n)-1 and all((a&b)==0 for a,b in combinations(f,2))
    return bytes(next(c for c in range(4) if (f[c]>>v)&1) for v in range(n))
G=section(lean,"def graph : Disk := ⟨","⟩")
ring=ints(section(G,"[","]"))
assert ring==(0,67,2,3,4) and '2^68 - 1' in G
N=68
W=range(N)
rawedges=[(int(u),int(v))for u,v in re.findall(r'\((\d+),(\d+)\)',G)]
edges={edge(*e) for e in rawedges}
seed=frommasks(ints(section(lean,'def seed : Coloring := ⟨','⟩')),N)
assert len(edges)==len(rawedges)==196 and all(0<=a<b<N for a,b in edges)
assert {e for e in edges if set(e)<=set(ring)}=={edge(*e)for e in arcs(ring)}
def adjacency(n,E):
    A=[set()for _ in range(n)]
    for u,v in E:A[u].add(v);A[v].add(u)
    return A
# Exact independent plane drawing. Solve the two Dirichlet problems by
# Gaussian elimination over Q, clear denominators and check the drawing directly.
# No planar graph theorem or numerical planarity routine is needed.
A=adjacency(N,edges)
hull=dict(zip(ring,[(-4,0),(0,-4),(6,0),(3,6),(-3,5)]))
interior=sorted(set(W)-set(ring))
M=[[Q(len(A[i]) if i==j else -int(j in A[i]))for j in interior]+
   [Q(sum(hull[v][d] for v in A[i]&set(ring))) for d in (0,1)]for i in interior]
for j,row in enumerate(M):
    s=row[j];assert s>0
    row[:]=[x/s for x in row]
    for i,other in enumerate(M):
        t=other[j]
        if t and j!=i:other[:]=[x-t*y for x,y in zip(other,row)]
hull.update((v,row[-2:])for v,row in zip(interior,M))
den=lcm(*(Q(x).denominator for xy in hull.values() for x in xy))
pts={v:tuple(int(x*den) for x in hull[v])for v in W}
assert len(set(pts.values()))==N
for v in interior:
    for axis in (0,1):assert len(A[v])*pts[v][axis]==sum(pts[w][axis]for w in A[v])
def cross(a,b,c):
    x,y=pts[a];u,v=pts[b];p,q=pts[c]
    return (u-x)*(q-y)-(v-y)*(p-x)
for a,b in arcs(ring):
    assert all(cross(a,b,c)>0 for c in W if c not in (a,b))
for a,b in edges:
    for c in W:
        if c not in (a,b) and cross(a,b,c)==0:
            assert any((pts[c][j]-pts[a][j])*(pts[c][j]-pts[b][j])>0 for j in (0,1))
for (a,b),(c,d) in combinations(edges,2):
    # Collinear touches are excluded by the preceding vertex-on-edge test.
    assert cross(a,b,c)*cross(a,b,d)>=0 or cross(c,d,a)*cross(c,d,b)>=0
# Extract the oriented triangular faces geometrically, checking that their
# interiors are empty and that they use every oriented edge exactly once,
# counting the reversed pentagon as the outside face.
def canonical(t):return min(t[i:]+t[:i] for i in range(len(t)))
faces=set()
for a,b in edges:
    for c in A[a]&A[b]:
        if c<b:continue
        t=(a,b,c) if cross(a,b,c)>0 else (a,c,b)
        assert cross(*t)>0
        if not any(all(cross(x,y,p)>0 for x,y in arcs(t))for p in W):faces.add(t)
dart=Counter(d for t in faces|{ring[::-1]}for d in arcs(t))
assert dart==Counter(d for e in edges for d in [e,e[::-1]]) and len(faces)==129
assert sum(cross(*t)for t in faces)==sum(cross(0,a,b)for a,b in arcs(ring))
Path("coordinates.tsv").write_text("v\tx_numerator\ty_numerator\tdenominator\n"+''.join(
    f"{v}\t{pts[v][0]}\t{pts[v][1]}\t{den}\n" for v in W))
print("plane drawing",len(pts),len(edges),len(faces),ring,"common denominator",den)
# Check the paper's 128 operations and the Lean shell against the drawing.
word=section(article,r'\begin{verbatim}',r'\end{verbatim}').split()
program=section(lean,'private def shell : List Op := [',']')
assert [s.replace('.cap ','').replace('.add ','').replace(' ','/') for s in
        re.findall(r'\.add \d+ \d+|\.cap \d+',program)]==word
rim=[32,3,4];seen=set(rim);used={edge(*p)for p in arcs(rim)};tiles=[canonical(tuple(rim))]
for op in word:
    k,*fresh=ints(op);assert 0<=k<len(rim)
    rim=rim[k:]+rim[:k]
    if fresh:
        z,=fresh
        a,c=rim[:2];assert z not in seen; seen.add(z)
        used.update([edge(a,z),edge(c,z)]);rim.insert(1,z)
        tiles.append(canonical((a,z,c)))
    else:
        assert len(rim)>=4
        a,z,c=rim[:3];assert edge(a,c) not in used
        used.add(edge(a,c));del rim[1]
        tiles.append(canonical((a,c,z)))
    assert len(set(rim))==len(rim) and tiles[-1] in faces and all(edge(*e)in used for e in arcs(rim))
assert set(tiles)==faces and len(tiles)==len(faces) and tuple(rim)==ring and seen==set(W) and used==edges
print("identical CCW faces from TeX and Lean shells",len(tiles),"steps",Counter('/'in op for op in word))
palette=range(4);pairs=list(combinations(palette,2))
# Boolean Warshall closure, all starts at once. A maximal component is a
# DISTINCT nonempty row of the reflexive transitive closure on that pair.
# Deliberately do not use the solver's growing frontier, DSU, quotient,
# claimed class size, Righi data or Lean lookup tables to generate moves.
def supports(A,c,p):
    V=[v for v,x in enumerate(c)if x in p]
    rows={v:(A[v]|{v})&set(V)for v in V}
    for k in V:
        fixed=rows[k]
        for j in V:
            if k in rows[j]:rows[j]|=fixed
    classes={frozenset(s)for s in rows.values()}
    assert sum(map(len,classes))==len(V) and all(v in rows[v]for v in V)
    assert all((s.isdisjoint(t)) for s,t in combinations(classes,2))
    return classes
def proper(c,E):return set(c)<=set(palette) and all(c[u]!=c[v]for u,v in E)
def discovery(s,E):
    a=adjacency(len(s),E); stack=[s]; known={s}; result={}
    while stack:
        c=stack.pop(); assert proper(c,E)
        moves={}
        for p in pairs:
            for block in supports(a,c,p):
                y=bytearray(c)
                for v in block:y[v]=p[int(c[v]==p[0])]
                g=bytes(y)
                assert g!=c and g not in moves and proper(g,E)
                moves[g]=(p,block)
                if g not in known:known.add(g);stack.append(g)
        result[c]=moves
    assert set(result)==known
    for c,ns in result.items():
        for g,t in ns.items():
            assert result[g][c]==t and t[1]==frozenset(i for i in range(len(c))if c[i]!=g[i])
    return result
def full(c,r=ring):return len({c[i]for i in r})==4
def word(c):return ''.join(map(str,c))
assert word(bytes(seed[i] for i in ring))=="03023" and proper(seed,edges)
graph=discovery(seed,edges)
H={f for f in graph if full(f)}
NF=graph.keys()-H
exitcount={f:len(graph[f].keys() & NF)for f in H}
F=Counter(exitcount.values())
assert (len(graph),len(NF),F)==(768,192,Counter({0:384,2:192}))
print("seed",word(seed),"labelled",len(graph),"NF",len(NF),"full",len(H),"F",sorted(F.items()))
print("degrees",sorted(Counter(map(len,graph.values())).items()),"arcs",sum(map(len,graph.values())),
      "exit arcs",sum(exitcount.values()),"charge",F[2]+4*F[4],2*F[0],"slack",F[2]+4*F[4]-2*F[0])
print("interior exchanges",sum(S.isdisjoint(ring)for ns in graph.values()for p,S in ns.values()),
      "singleton exchanges",sum(len(S)==1 for ns in graph.values()for p,S in ns.values()))
print("component counts by pair",[(p,sorted(Counter(sum(q==p for q,S in ns.values())for ns in graph.values()).items()))for p in pairs])
# Edge cases for the replay method. Absent color, isolated vertex, empty
# induced graph, three or more components, non-boundary component.
assert supports([set()]*4,bytes([0,0,0,2]),(0,1))=={frozenset([i])for i in (0,1,2)}
assert supports([set()]*2,bytes([0,0]),(1,2))==set()
fan={edge(*p)for p in arcs(list(range(5)))}|{(0,2),(0,3)}
fc=discovery(bytes([0,1,2,3,1]),fan)
assert len(fc)==96 and sum(full(f,range(5))for f in fc)==72
print("controls OK including Ueno chorded n=0 fan",len(fc))
# Distance is a diagnostic only. Work inside H only after the whole-class counts.
def dist(roots,allowed,D):
    d={v:0 for v in roots};q=deque(d)
    while q:
        f=q.popleft()
        for g in D[f]:
            if g in allowed and g not in d:d[g]=d[f]+1;q.append(g)
    return d
sealed={f for f in H if exitcount[f]==0}
distance=dist(sealed,H,graph)
print("distances in H from sealed",sorted(Counter(distance.get(f,-1)for f in H).items()),
      "in class from NF",sorted(Counter(dist(NF,graph,graph).values()).items()))
unseen=H.copy();hc=[]
while unseen:
    k=set(dist([min(unseen)],H,graph));unseen-=k
    a=len(k&sealed);cap=sum((exitcount[v]//2)**2 for v in k)
    near=sum((exitcount[v]//2)**2 for v in k if distance.get(v,999)<=2)
    hc.append((len(k),a,cap,near,cap-2*a,near-2*a))
print("H components (size, sealed, capacity, near, full slack, distance margin)",sorted(Counter(hc).items()))
# Decode independently the literal packed fields as integers, including
# every support and directed parent, and match against discovered states.
def picks(name):
    return [(int(w),int(hexstr,16))for w,hexstr in re.findall(r'pick (\d+) (0x[0-9a-f]+)',section(lean,'private def '+name+' ','\n\n' if name in ('row','pieces') else '\n'))]
def part(table,i):
    w,x=table;return (x>>(i*w))%2**w
one,=picks('single');join,=picks('joint');flags,=picks('tag');parents,=picks('parent')
columns=picks('row'); split,=picks('pieces');assert len(columns)==4
leanstates=[frommasks([part(one,part(col,i))for col in columns],N) for i in range(768)]
assert len(set(leanstates))==768 and set(leanstates)==set(graph) and leanstates[0]==seed
assert set(part(one,i)for i in range(50))=={mask(v for v in W if f[v]==a)for a in palette for f in graph}
unions={part(join,i):part(split,i) for i in range(108)}
assert len(unions)==108
assert {mask(v for v in W if f[v]in p)for p in pairs for f in graph}==unions.keys()
for i,f in enumerate(leanstates):
    assert part(flags,i)==exitcount.get(f,-1)+1
    if i:assert part(parents,i)<i and f in graph[leanstates[part(parents,i)]]
    for p in pairs:
        union=mask(v for v in W if f[v]in p);z=unions[union]
        assert {mask(s)for q,s in graph[f].values()if q==p}==({union} if not z else {z,z^union})
print("Lean agrees on 768 distinct words, all predecessor edges, buckets, 50 classes of vertices, 108 unions and 4608 pair partitions")
# Verify all printed orbits and cells, with labelled multiplicity.
def normal(f):
    t=bytes(dict.fromkeys(f))
    return bytes(t.index(a) for a in f)
reps=[]; table=[]
for row in article.splitlines():
    m=re.match(r'^\s*(\d+) & \\texttt\{([0-9a-f]{34})\} & (.+?) \\\\$',row)
    if not m:continue
    idx,hexword,tail=m.groups();assert int(idx)==len(reps)
    z=int(hexword,16);f=bytes((z>>(2*i))&3 for i in reversed(W))
    assert f==normal(f) and f in graph and set(f)==set(palette)
    reps.append(f);table.append(tail.split(" & "))
assert seed==reps[0] and len(set(reps))==len(reps)==32
assert {bytes(p[c] for c in f) for p in permutations(palette) for f in reps}==set(graph)
for i,(f,row) in enumerate(zip(reps,table)):
    e,d,*cols=row
    assert len(cols)==6 and e==str(exitcount.get(f,'--')) and int(d)==len(graph[f])
    assert not i or min(reps.index(normal(g))for g in graph[f])<i
    for p,cell in zip(pairs,cols):
        assert [reps.index(normal(g))for g,(q,S)in graph[f].items()if q==p]==([i] if cell==r'$\cdot$' else [int(cell)]*2)
print("TeX agrees on all 32 representatives, 192 pair cells with multiplicity, orbit sum",sum(len(graph[f])for f in reps))
# Independent check on the source and on the extension lemma's use here.
# The audit matched two upstream archives. Pin their shared files for offline use.
data=Path('../prior/witness67.txt').read_bytes()
assert sha256(data).hexdigest()=='8bf9ac4fa23047012639febfc81db2e09ba64ca20ef9dc56e9b6d901e0379a2c'
assert sha256(Path('../prior/Righi-LICENSE').read_bytes()).hexdigest()=='1ef0770faab0f2304c48a541b2054ee7a8e82a443c8f5e66db3b00b4ab24476b'
print("Righi file",sha256(data).hexdigest())
righi={edge(int(i),int(j))for i,j in re.findall(rb'^E (\d+) (\d+)$',data,re.M)}
assert len(righi)==195 and {y for x,y in righi if x==0}=={1,2,3,4,5}
E0={(i-1,j-1)for i,j in righi if i>0}
extra={(0,66),(1,66),(2,66),(0,67),(2,67),(66,67)}
assert edges==E0|extra and len(E0)==190
olddata=[bytes(c-97 for c in word)for word in re.findall(rb'^C \d+ \S+ ([a-d]+)$',data,re.M)]
assert len(olddata)==10 and seed==olddata[0]+bytes([2,3])
old=discovery(olddata[0],E0)
assert set(olddata)<=set(old) and set(old)=={f[:66]for f in graph} and all(full(c,range(5))for c in old)
ext={c:{c+bytes(xy) for xy in product(palette,repeat=2)if proper(c+bytes(xy),extra)}for c in old}
assert set.union(*ext.values())==set(graph)
types=Counter()
for c,fiber in ext.items():
    i,=[i for i in range(5)if c[i]==c[(i+2)%5]]
    types[i]+=1
    assert set(dist([min(fiber)],fiber,graph))==fiber
    assert Counter(exitcount.get(f,-1)for f in fiber)==({0:1}if i else {-1:2,2:2})
    for g,(p,S)in old[c].items():
        assert any(z[:66]==g and p==q and S==(T&set(range(66))) for f in fiber for z,(q,T)in graph[f].items())
assert len(old)==480 and [types[i]for i in range(5)]==[96]*5
print("old component sizes, repeated frequencies, fibers, old directed lifts",len(old),sorted(types.items()),sorted(Counter(map(len,ext.values())).items()),sum(map(len,old.values())))
# Stable listing independently sorted by color word; every entry names the
# pair, bitmask of its component in hex and target 0-based sorted-state ID.
idof={f:i for i,f in enumerate(sorted(graph))}
with open("states.tsv","w")as out:
    print("id\tword\tboundary\texits\tpair:support:target",file=out)
    for f,i in idof.items():
        moves=sorted((word(p),mask(S),idof[g]) for g,(p,S)in graph[f].items())
        print(i,word(f),word(f[j]for j in ring),exitcount.get(f,'NF'),
              ' '.join(f'{p}:{s:x}:{j}'for p,s,j in moves),sep='\t',file=out)
print("states.tsv sha256",sha256(Path('states.tsv').read_bytes()).hexdigest())
