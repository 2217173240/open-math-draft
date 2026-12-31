#!/usr/bin/env python3
"""Independent exact checks. Run with python3 check.py (3.9+, standard library).
All vertex-labelled instances at k=3,4 up to permutation of colour names.
No floating point, external files, optimization packages or Lean dependencies.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run with assertions enabled")
size = int.bit_count if hasattr(int, "bit_count") else lambda n: bin(n).count("1")

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

def extend(columns, v, k):
    """A colour is a nonzero column of the vertex/colour incidence matrix.
    Add a list by splitting each existing column type in all possible ways,
    then introduce exactly the required number of fresh colours."""
    old = sorted(Counter(columns).items())
    def split(j, left, cur):
        if j == len(old):
            yield tuple(sorted(cur + [1 << v]*left))
            return
        c, count = old[j]
        for use in range(min(count, left)+1):
            yield from split(j+1, left-use, cur+[c]*(count-use)+[c | (1 << v)]*use)
    yield from split(0, k, [])

def all_columns(k):
    # First three vertices independent. Quotient only their permutations,
    # with exact orbit multiplicity. Clique rows remain ordered throughout.
    states = [()]
    for i in range(3):
        states = [s for c in states for s in extend(c,i,k)]
    assert len(set(states)) == len(states)
    relabellings = [[sum(1<<pi[i] for i in range(3) if a>>i & 1)
                     for a in range(8)] for pi in permutations(range(3))]
    def rest(c,v):
        if v == k+1:
            yield c
            return
        for d in extend(c,v,k):
            yield from rest(d,v+1)
    for c in states:
        orbit = {tuple(sorted(perm[a] for a in c)) for perm in relabellings}
        if c == min(orbit):
            for d in rest(c,3):
                yield d,len(orbit)

def coefficient(k):
    # Independently count all multisets of nonzero 0/1 columns with all
    # row sums k by multiplying their truncated geometric series.
    n = k+1
    d = Counter({(0,)*n:1})
    for b in product((0,1),repeat=n):
        if not any(b):
            continue
        for state,count in list(d.items()):
            for mult in range(1,1+min(k-a for a,x in zip(state,b) if x)):
                d[tuple(a+x*mult for a,x in zip(state,b))] += count
    return d[(k,)*n]

def lists(c,k):
    return tuple(sum(1<<j for j,col in enumerate(c) if col>>i & 1) for i in range(k+1))

def ranges(rows):
    # Directly colour vertices in order. All three initial vertices are
    # nonadjacent. Every subsequent vertex is adjacent to every predecessor.
    r = {0}
    for i,mask in enumerate(rows):
        allowed = tuple(bits(mask))
        r = {s|a for s in r for a in allowed if i < 3 or not s & a}
    assert r
    return r

def faces(r,k):
    if size(r)<k:
        return ()
    if size(r)==k:
        return (r,)
    assert size(r)==k+1
    return tuple(r^a for a in bits(r))

def certify(rows,k):
    """Try to disprove equality by finding threshold+1 ranges no two of
    which can contain the same blocker. Each requires a separate unit of
    weight even for arbitrary real covers. A short greedy search is enough
    on most instances. If needed, raise dual weights to successive
    saturation thresholds and verify the certificate blocker by blocker."""
    assert all(size(x)==k for x in rows)
    rs = ranges(rows)
    x,y,z = rows[:3]
    tiny = any(size(r)<k for r in rs)
    assert tiny == bool(x & y & z)
    if tiny:
        return "infeasible"
    goal = 1 + k*((k+1)//2)
    forced = {r for r in rs if size(r)==k}
    # An actual k-range has just one k-subset, so its blocker is forced.
    # Determine equality from the incidence data, then compare with the
    # claimed classification. Do not assume the classification in the test.
    sharp = len(forced)==goal and all(any(h & r == h for h in forced) for r in rs)
    predicted = (size(x|y|z)==k+(k+1)//2 and
                 any(all(c==a for c in rows[3:]) for a in rows[:3]))
    assert sharp==predicted, (k,rows,"classification",len(forced))
    if sharp:
        return "sharp"
    if len(forced)>goal:
        return "strict-forced"
    need = goal+1-len(forced)
    pool = [r for r in sorted(rs-forced) if not any(h in forced for h in faces(r,k))]
    witness = []
    for r in pool:
        if all(size(r&s)<k for s in witness):
            witness.append(r)
        if len(witness)==need:
            break
    method = "strict-greedy"
    if len(witness)<need:
        # Give the singleton constraints priority. Raise all remaining
        # active weights. Freeze precisely the ranges incident to a full
        # column. Ranges sharing that column cannot be raised any further.
        active={r:faces(r,k) for r in pool}
        dual=Counter(forced)
        used=Counter(forced)
        while active:
            deg=Counter(h for area in active.values() for h in area)
            step=min((1-used[h])*Q(1,d) for h,d in deg.items())
            assert step>0
            for r in active:
                dual[r]+=step
            for h,d in deg.items():
                used[h]+=step*d
            active={r:area for r,area in active.items() if all(used[h]<1 for h in area)}
        assert all(y>=0 for y in dual.values())
        assert all(sum(dual[r] for r in rs if h&r==h)<=1 for h in used)
        assert sum(dual.values())>goal, ("No certificate",rows,k,len(forced),len(pool),sum(dual.values()))
        return "strict-rational"
    cert = forced | set(witness)
    assert len(cert)>goal and cert <= rs
    assert all(size(r&s)<k for r,s in combinations(cert,2))
    return method

def exhaustive(k):
    counts = Counter()
    tested=external=0
    sizes=set()
    equal=[]
    for c,mult in all_columns(k):
        rows=lists(c,k)
        outcome=certify(rows,k)
        sizes.add(len(c))
        if any(a&7==0 for a in c):
            external+=mult
        counts[outcome]+=mult
        tested+=1
        if outcome=="sharp":
            equal.append((rows,mult))
    actual=sum(counts.values())
    assert actual==coefficient(k) and sizes==set(range(k,k*(k+1)+1))
    print("k",k,"tested",tested,"weighted",actual,"palette sizes",min(sizes),"to",max(sizes),
          "with exterior clique colours",external,dict(sorted(counts.items())),flush=True)
    print("sharp (vertex masks, terminal orbit multiplier)",equal,flush=True)

def span(a,b):
    return (1<<b)-(1<<a)

def balanced(k):
    m=k//2
    h=k-m
    # Build the three pairwise intersections from disjoint bit intervals.
    a,b,c=span(0,m),span(m,2*m),span(2*m,2*m+h)
    private=span(2*m+h,k+h)
    return (a|b|private,a|c,b|c)

def variants():
    print("k=2 boundary (outside target), then k=3..10, each terminal as common clique list")
    for k in range(2,11):
        t=balanced(k)
        for a in set(t):
            rows=t+(a,)*(k-2)
            rs=ranges(rows)
            forced={r for r in rs if size(r)==k}
            assert len(forced)==1+k*((k+1)//2)
            assert all(any(h&r==h for h in forced) for r in rs)
            assert any(size(r)>k for r in rs)  # reversed containment impossible
            assert all(any(h&r==h for r in rs) for h in forced)
            if k>=3:
                assert certify(rows,k)=="sharp"
        print(k, "optimum",len(forced))
    a,b,c = balanced(4)
    assert certify((a,b,c,a,b),4).startswith("strict")
    print("k=4 different rows equal to different terminal lists give strict inequality")

def graph():
    k=3
    t=balanced(k)
    rows=t+(t[0],)
    rs=ranges(rows)
    palette=tuple(bits(t[0]|t[1]|t[2]))
    H=tuple(sum(z) for z in combinations(palette,k))
    forced={r for r in rs if size(r)==k}
    # Wrong semantics: every 4-range would fail reversed containment, yet
    # a single 3-set suffices with mere intersection on this five-colour pot.
    assert any(all(r&h!=r for h in H) for r in rs)
    assert all(H[0]&r for r in rs)
    assert not any(all(h&r==h for r in rs) for h in H)
    assert set(H)-forced and all(any(h&r==h for h in forced) for r in rs)
    # Check extension directly for all extra-list multisets on this palette.
    for b in (6,7):
        bad=total=0
        for extra in combinations_with_replacement(H,b):
            total+=1
            extends=any(all(h & ~r for h in extra) for r in rs)
            if not extends:
                bad+=1
                assert set(extra)==forced
        assert bad==int(b==7)
        print("balanced k=3 b",b,"extra-list multisets",total,"uncolourable",bad)
    outside = 1<<30
    assert all((H[0] ^ next(bits(H[0])) | outside) & ~r for r in rs)
    assert not any(all(h & ~r for h in tuple(forced)*2) for r in rs)
    # Any larger palette relabels without affecting containments.
    recode=lambda r: sum(1<<(i.bit_length()*17+5) for i in bits(r))
    assert ranges(tuple(map(recode,rows)))==set(map(recode,rs))
    print("proper subset vs reversed/intersection, redundant blockers, repeats, external colour and relabelling checked")

def real_weights():
    # Completely disjoint lists. The 3-faces of any 4-range are naturally
    # indexed by the omitted vertex. Use a nonconstant irrational primal.
    rows=tuple(span(3*i,3*i+3) for i in range(4))
    rs=ranges(rows)
    allH=[sum(c) for c in combinations(bits(span(0,12)),3)]
    # Pair (u,v) represents u+v*sqrt(2). Positivity of 1/2-sqrt(2)/4
    # follows from 1/4 > 2/16. Remaining weights are plainly positive.
    coeff=[(Q(0),Q(1,4)),(Q(1,2),-Q(1,4)),(Q(1,5),Q(0)),(Q(3,10),Q(0))]
    assert Q(1,2)**2 > 2*Q(1,4)**2
    weights={}
    for h in allH:
        load=sum(h&r==h for r in rs)
        assert Q(load,3)<=1      # dual assigns 1/3 to every range
        if load:
            missing,=[i for i,s in enumerate(rows) if not s&h]
            weights[h]=coeff[missing]
    def add(vals):
        return tuple(map(sum,zip(*vals)))
    assert all(add(w for h,w in weights.items() if h&r==h)==(1,0) for r in rs)
    opt=Q(len(rs),3)
    assert add(weights.values())==(opt,0) and opt==27
    print("irrational feasible primal and rational dual agree at",opt,
          "support",len(weights),"of",len(allH),"blockers")

def paper_counterexample():
    A=span(0,3)
    W=span(3,6)
    J=W
    for s in bits(J):
        d,w=size(A&~s),size(W&~s)
        assert (d,w)==(3,2) and 3*d*w==18
    assert certify((A,A,W,J),3)=="strict-forced"
    # Every possible representative (incl. external) leaves d+w>=5.
    assert min(size(A&~s)*size(W&~s) for s in bits(span(0,7)))==6
    print("paper-only rho=3, X=Y={0,1,2}, Z=J={3,4,5}: d=3 w=2 for every representative, M=18")

if __name__=="__main__":
    paper_counterexample()
    real_weights()
    graph()
    variants()
    exhaustive(3)
    exhaustive(4)
    print("PASS")
