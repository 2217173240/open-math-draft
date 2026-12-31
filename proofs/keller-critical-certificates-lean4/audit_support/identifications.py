"""Graph identifications and negative controls. Uses only the independent exact.py primitives."""
from exact import *
import ast
def n12():
    # Read Figure 1a of Hovey et al. directly left-to-right B1...B4.
    # IDs R1..4, B1..4, G1..4. Figure 2 gives the MISSING red/green pairs.
    E={pair(i+4,v) for i,vs in enumerate([(0,1,8),(1,8,9,10),(1,2,3,10),(3,10,11)]) for v in vs}
    E.update((r,g+8) for r,missing in enumerate([{0},{0,1,2},{2},{2,3}]) for g in range(4) if g not in missing)
    assert len(E)==23
    K=E|{(4,7)}
    print('Hovey N12, added B1B4, (core,far pairs)',verify_host(12,E,4,7,K))
    # Literal-only parse of a published Chvatal graph edge list. No library code runs.
    L=ast.literal_eval((base/'audit_support/chvatal.txt').read_text())
    C={pair(i,j) for i,ns in L.items() for j in ns};assert len(C)==24
    def search(image):
        u=len(image)
        if u==12:return image
        for v in range(12):
            if v not in image and all(((i,u) in K)==(pair(image[i],v) in C) for i in range(u)):
                r=search(image+[v])
                if r:return r
    iso=search([]);assert iso and {pair(iso[i],iso[j]) for i,j in K}==C
    print('R1..4 B1..4 G1..4 map to Chvatal labels',iso)
    # Distinguish Keller §2 from the surrounding informal examples. Independently
    # try all 3^11 words with the color of vertex zero fixed by symmetry.
    ct=co.Counter()
    for tail in it.product(range(3),repeat=11):
        w=(0,)+tail
        bad=tuple(e for e in C if w[e[0]]==w[e[1]])
        if len(bad)<=1:ct[bad]+=1
    assert not ct[()] and paint(12,C,4)
    failed={e for e in C if not ct[(e,)]}
    assert failed=={e for e in C if not paint(12,C-{e})}=={(2,3),(6,11),(7,8),(9,10)}
    assert all(paint(12,{e for e in C if i not in e}) for i in range(12))
    print('Chvatal vertex-critical. Edge removals still not colorable',sorted(failed))
    valid=[]
    for u,v in sorted(C):
        G=C-{(u,v)};A=neigh(12,G)
        if paint(12,G) and all(A[i]&A[j] or not paint(12,G|{(i,j)}) for i,j in it.combinations(range(12),2) if (i,j) not in G):
            verify_host(12,G,u,v,C);valid.append((u,v))
    assert valid==[(2,8),(3,7),(6,10),(9,11)]
    print('Edge-deletion MPGCs',valid)
    seen=set();found=[]
    def extract(J):
        if frozenset(J) in seen:return
        seen.add(frozenset(J))
        drops=[e for e in J if not paint(12,J-{e})]
        if not drops:found.append(J)
        for e in drops:extract(J-{e})
    extract(C)
    assert len(found)==4
    for J in found:
        assert critical(12,J)==22
        for x,z in ((3,7),(7,3)):
            assert list(trials(12,J,x,z))
            verify_host(12,C-{(3,7)},x,z,J)
    print('Four labelled critical subgraphs (removed pairs)',sorted(sorted(C-J) for J in found))
def checks():
    # Distinguish excluding existing contacts from forcing a non-edge, using a
    # known host, so this negative control does not rely on the claimed test.
    G12=g12();_,M=myc(5)
    assert verify_host(12,G12,0,6,M)
    assert not any(t[5] for t in trials(11,M,0,6))
    # The two degree-four edge orbits on an odd-cycle Mycielskian.
    # A selected coloring in the trial must not be confused with (H).
    for k in [7,9,11,13]:
        n,K=myc(k);A=neigh(n,K)
        for z in [1,k+1]:
            assert 3 not in A[0] and not (A[0]-{z})&A[3]
            c=paint(n,K-{(0,z)}|{(0,3)})
            assert c and c[0]==c[z]!=c[3]
        print('M(C%d), both degree-four marks fail H at original vertex 3'%k)
    # Every certificate on the marked host restricts to a bare trial. Here the
    # restored host is a proper supergraph on the very same certificate vertices.
    for m in (3,5):
        n,K=rooted(m);Y=K-{(0,4)}
        G=saturate(n,Y,391*m)
        assert G-Y and verify_host(n,G,0,4,K)
        d=paint(n,G);A=neigh(n,Y)
        assert d[0]==d[4] and len({d[v] for v in A[0]})==2
        assert all(any(d[b]!=d[v] and not A[b]&A[v] for b in A[0])
                   for v in range(4,n) if d[0]!=d[v])
        print('m',m,'extra edges on image',len(G-Y),'induced requirement would discard this embedding')
    # Verify a real counterexample to passing (H) to an arbitrary edge-minimal
    # extraction, including a complete coloring witness (column count ten).
    n=10;x=10;z=17
    W={pair(i,j) for i,j in it.combinations(range(10),2) if (i-j)%2 and j-i>1}
    W.update(pair(i+10,j) for i in range(8) for j in (i,i+1,i+2))
    K=W|{(x,z)}; H=K.copy()
    for uv in sorted(W,reverse=True):
        if not paint(18,H-{uv}):H.remove(uv)
    assert critical(18,H)==34
    B=neigh(18,H)
    assert len(B[x])==4 and 4 not in B[x] and not B[4]&(B[x]-{z})
    c=paint(18,(H-{(x,z)})|{(4,x)})
    assert c and c[x]==c[z]!=c[4]
    print('W18 + marked edge: remove',sorted(K-H),'to get an edge-critical H. H - marked edge coloring', ''.join(map(str,c)),'w=4 has no contact and differs.')
if __name__=='__main__':
    n12();checks();print('OK')
