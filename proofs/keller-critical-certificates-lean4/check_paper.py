"""Check the actual typeset color and attachment tables from the paper.
Requires Python 3 only. Run with python3 -B check_paper.py in this directory.
"""
import re
from pathlib import Path
from itertools import combinations, product
from finite import make

src=Path("paper/certificates.tex").read_text()

def table(n):
    part=src.split(r"\begin{tabular}")[n].split(r"\end{tabular}")[0]
    rows=[]
    for line in part.splitlines():
        if "&" in line:
            rows.append([s.strip().replace("$","").replace("_","") for s in line.strip().rstrip("\\").split("&")])
    return rows[1:]

def edge(u,v):
    assert u!=v
    return tuple(sorted((u,v)))

def adj(V,E):
    N={v:set() for v in V}
    for u,v in E:N[u].add(v);N[v].add(u)
    assert all(not (N[u]&N[v]) for u,v in E)
    return N

# A single private part for all remaining far vertices.
for count in (1,2,8):
    far={f"f{i}" for i in range(count)}
    fixed={"x","a","b","c"}
    private={row[0] for row in table(1)}
    col={"x":"0","a":"1","b":"1","c":"2"}|{k:"0" for k in far}
    E={edge("x",v) for v in "abc"}
    for u,old,new,clr in table(1):
        col[u]=clr
        for v in old.split(","):
            E.update(edge(u,t) for t in (far if v=="F" else {v}))
        if new!=r"\varnothing":E.update(edge(u,v) for v in new.split(","))
    N=adj(far|private|fixed,E)
    assert all(col[u]!=col[v] for u,v in E)
    assert N["x"]==set("abc") and all(N[p]&N["x"] for p in private)
    for w in far:
        assert not N[w]&N["x"] and all(N[w]&N[y] for y in "abc")
        base=["x","a","U","V","b"]; shadows=["W",w,"Q","L","c"]
        for i in range(5):
            assert base[(i+1)%5] in N[base[i]]
            assert {base[i-1],base[(i+1)%5],"D"} <= N[shadows[i]] | ({"x"} if shadows[i]==w else set())
    print("Shared gadget, far vertices",count,"fresh vertices",len(private),"verified")

groups={}
leaves="xabcz"
E={edge(0,v) for v in range(1,5)}
index=5
for name,*links in table(2):
    group=[]
    for s in filter(None,links):
        E.update(edge(index,leaves.index(c)) for c in s)
        if group:E.add(edge(index,group[-1]))
        group.append(index)
        index+=1
    groups[name]=group
assert index==21 and E==make()
rows=table(3)
assert len(rows)==9
for br,x,cols,*rest in rows:
    d=dict(enumerate(x+cols))
    gap=set(groups.get(br,[]))
    for (name,g),word in zip(groups.items(),rest[:-1]):
        if name==br:assert word=="---";continue
        assert len(word)==len(g)
        d.update(zip(g,word))
    assert set(d)==set(range(21))-gap
    assert set(rest[-1])==set("012") and all(a!=b for a,b in zip(cols,rest[-1]))
    assert {(u,v) for u,v in E if u in d and v in d and d[u]==d[v]}==(
        {edge(0,leaves.index(br[1]))} if br.startswith("x") else set())
    print("Color row",br,cols,"verified")

# Check the constraints for every assignment of the four leaves from three colors.
def possible(g,cols):
    for p in product("012",repeat=len(g)):
        q=dict(enumerate("?"+cols))|dict(zip(g,p))
        if all(q[u]!=q[v] for u,v in E if u in q and v in q):return True
    return False
for row in product("012",repeat=4):
    if len(set(row))<=2 and len(set(row[:3]))>1:
        assert not all(possible(g,"".join(row)) for g in groups.values())
print("All leaf-color constraints verified")

for m in (3,5,9,19):
    n=21+3*m
    R=set(E)
    for i in range(3*m):
        R.add(edge(21+i,21+((i+1)%(3*m))))
        R.add(edge(21+i,1+i%3))
    assert len(R)==6*m+41
    N=adj(range(n),R)
    assert all(len(N[v])==3 and N[v]&{1,2,3} for v in range(5,n))
    assert all((N[v]&N[4])-{0} for v in (1,2,3))
    R.remove((0,4))
    R.update(edge(21+3*j,21+3*i+2) for i in range(m) for j in range(m) if i!=j)
    N=adj(range(n),R)
    colors="".join(rows[0][1:-1])+rows[0][-1]*m
    assert len(colors)==n and all(colors[u]!=colors[v] for u,v in R)
    for i,j in combinations(range(m),2):
        a,b,c,other=21+3*i,22+3*i,23+3*i,21+3*j
        assert b in N[a] and b not in N[other] and c in N[other]&N[b]
    print("Protected witnesses verified for m =",m)
