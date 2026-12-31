"""Build and check finite witnesses independently of the Wave 9d coloring table.
Run: python3 finite.py --emit > Palette.lean
The output is data only. Lean validates every witness on its own.
"""
import sys
from itertools import combinations, permutations, product

def make():
    # 0 = x, 1,2,3 = a,b,c, 4 = z, 5..20 are the five path blocks.
    edges = {(0, j) for j in range(1, 5)}
    def path(first, links):
        for v, ls in enumerate(links, first):
            edges.update((j, v) for j in ls)
            if v != first:
                edges.add((v - 1, v))
    for k, (a,b,c) in enumerate([(1,2,3),(2,3,1),(3,1,2)]):
        path(5+4*k, [(c,4),(a,),(b,),(c,a)])
    path(17, [(3,1),(2,4)])
    path(19, [(1,2),(3,4)])
    assert len(edges) == 41
    return edges

def witness(edges, missing, want_constant=False):
    # Backtracking on the actual edge set. No path table or greedy-repair rule.
    by_end=[set() for _ in range(21)]
    for a,b in edges-{missing}:
        by_end[b].add(a)
    colors=[]
    def rec():
        v=len(colors)
        if v == 21:
            if want_constant: return tuple(colors)
            for p in permutations(range(3)):
                if all(colors[i+1]!=p[i] for i in range(3)):
                    return tuple(colors) + p
            return
        for c in range(3):
            if any(c==colors[u] for u in by_end[v]):continue
            if want_constant and 1 <= v <= 4 and c != 0:continue
            colors.append(c)
            row=rec()
            if row:return row
            colors.pop()
    return rec()

def script():
    edges=make()
    emit='--emit' in sys.argv
    def out(*t):
        if emit:print(*t)
    # The word at position 21+r is the periodic color on residue class r.
    masks=[sum(2**v for v in range(21) if tuple(sorted((u,v))) in edges) for u in range(21)]
    out('private def mask : ℕ → ℕ')
    for i,m in enumerate(masks):
        out(f'  | {i} => {m}')
    out('  | _ => 0\n')
    out('/-- Base-three digits 0 to 20 give the fixed colors and 21 to 23 the ring period. -/')
    out('private def rowData : ℕ → ℕ')
    for i,j in sorted(edges):
        row=witness(edges,(i,j))
        assert row and all((row[u]==row[v]) == ((u,v)==(i,j)) for u,v in edges)
        out(f'  | {21*i+j} => {sum(c*3**k for k,c in enumerate(row))} -- {i},{j}  '+''.join(map(str,row)))
        if not emit:print(f'{i:2} {j:2}', ''.join(map(str,row[:21])),''.join(map(str,row[21:])))
    out('  | _ => 0\n')
    mono=witness(edges,None,True)
    assert mono and mono[1:5]==(0,)*4
    out('private def monoData : ℕ :=',sum(c*3**k for k,c in enumerate(mono)),'--',''.join(map(str,mono)))
    assert witness(edges,None) is None
    if not emit:print('No proper fixed coloring extends to a three-color period. Constant-leaf row',mono)
if __name__=='__main__':script()
