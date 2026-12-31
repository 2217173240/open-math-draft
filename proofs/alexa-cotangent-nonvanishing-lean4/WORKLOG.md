# c98 · Signed cotangents at the opposite-corner fixed points

> This record describes the initial research and tests. Local scripts for exploration, prebuilt environments and cached third-party sources are omitted. The release includes the proof and exact replay.

All times on 30 December 2026 are UTC. This folder concerns the planar Remark 1 only.

## Source and priority, 09:21–09:28

The primary source uses a simple domain, signed areas, a strict positive kernel (90–107), the spoke-weight sum (180–209), a specific rational map (395–409), and either of its two projective fixed points (451–464). Lines 483–501 give the inversion argument and the collinearity discussion. Lines 510–524 and 549–552 are the conditional theorem and conjecture. The author expressly allows a straight angle at 887. I checked the latest unversioned paper independently, the author’s demonstration, the original public Lean statements and the earlier screening files. The comparison and searchable evidence are in [PRIORITY.md](PRIORITY.md). I found no full prior answer in those checks. This is a bounded search.

The replay script initially omitted the unnumbered first page for multi-page Left to Solve queries and then encountered the other manifest's different key layout. Both errors were corrected by including the base response and reconciling unique IDs and totals for every query. A missing WRS shard was acquired from the public text service before accepting the extra full-text query. A changed 1337 research branch was re-read recursively.

## Choice of proof, 09:28 onward

The proposal suggested using inversion and four turns. I use a single opposite pair, avoiding any argument by cyclic order on a circle. As a method comparison I read the signed mixed-determinant and Gram identities of c92 (Solution_Full.lean, lines 42–68). The present calculation uses the ordinary Euclidean determinant in dimension two. No result or code from that project is needed.

Write the inverted corners as p, q=p+a, r=p+a+b, s=p+b, and put D=[a,b], x=[p,b], y=[a,p], X=x+D, Y=y+D. Put A=|a|², B=|b|², C=a·b, G=A x X + B y Y. With positive scaling the numerator is D G. The turns on diagonal 02 scale to

    U = X (a·p) + y (b·r),     V = x (a·r) + Y (b·p).

The determinant expansion D z = [z,b] a + [a,z] b gives U+V=2D(p·r), DU=G+2C X y, DV=G+2C x Y. Thus

    D G (U+V) = D² U V + G² − 4 C² x X y Y.

The last two terms together are nonnegative. If x X y Y ≤ 0 this is direct. Otherwise they equal (A x X − B y Y)² + 4 D² x X y Y. Hence UV>0 forces D≠0 and the desired strict sign. One of the diagonals has such a pair by closed segment disjointness. This version uses no division by D, no strict convexity, no square roots and no fan-area division at the pole stage.

## Proof and exact checks, 09:30–09:38

[Solution_Full.lean](Solution_Full.lean) defines closed segments by real parameters, with six distinctness inequalities and two disjointness conditions. The all-collinear possibility is excluded inside the proof by writing c and d as points of the line ab. Intersecting opposite lines with nonpositive endpoint products gives a common point whose parameters are both in the closed unit interval. Otherwise the two separation tests force an opposite pair with strictly positive product. The source fraction is imposed at a finite argument with nonzero denominator. Clearing it excludes each of the four vertices and proves the reciprocal identity. Positive scaling and (7) in the paper then prove the stronger sign result. The proof avoids ambient polygon libraries and any imported formal paper.

The first five-minute wait for the shared lock expired without running Lean. I resumed with a bounded half-second retry interval. Only two Lean runs took the lock. At 09:37:34–09:37:43 the first found an unnormalized real zero cast, two redundant simp rules, a reversed order in the rotated sum and an unnecessary tactic after denominator clearing. These were corrected by simplifying the cast, dropping the unused rules, commuting the rotated sum and removing the redundant step. The final [Lean run](verification/lean.log), 09:38:02–09:38:09, passed all three public declarations on 4.33.1 with no warnings. The verifier checks the full printed dependency lists and releases only its own lock. No Lean project or library build was run.

[checks.py](verification/checks.py) uses Python's standard-library fractions, tests the explicit fractional map at every corner and both roots, and tests closed-segment intersections using bounding boxes and endpoint orientations. It checks all four rotations of the inverted formulas, including each length and determinant scaling separately. The [log](verification/numerical.log) records ordered inputs with no quotient by congruence. For initial p in the five-by-five integer grid, nonzero edge vectors in the three-by-three grid, distinct nonzero w and both projective roots there were 2,008 finite tests and eight infinite roots. Of 1,880 finite simple cases (940 each orientation), 480 were poles, 448 had a straight turn, 48 regular cases had negative sum after orientation normalization and 48 poles produced a spurious zero under totalized division. Categories overlap.

**Failed variants and boundary tests.** In this list take reciprocal vertices and v=0 unless otherwise noted.

* Positivity fails even for a convex polygon. The input w=(-1+2i,1+2i,1+4i,-1+4i) gives −7/4, with 28/5 at the other root −i/3. Reversing the order gives 7/4 and −28/5. Two negative fan areas can instead give 1/2 for w=(1+i,2+i,2+2i,1+2i).
* A finite fixed point can be singular. The convex example w=(i,1+i,1+2i,2i) has t₃=0 and N=1/800. The convex w=(i,1+2i,1+3i,2i) has N=1/20000 and the finite terms in twice the sum are 2, −1, −1. If one silently sets 1/0 to zero the last term becomes zero too, giving a false counterexample to the intended statement. Both examples have a genuine pole.
* Neither arbitrary polygons nor arbitrary insertion points work. The crossed w=(i,2−i,3−i,1+i) gives zero with D=2, so collinearity of the inverses is not necessary. The shifted line w=(i,1+i,3+i,2+i) gives zero with D=0. A line through zero instead gives four undefined quotients. For the nonfixed strictly convex vertices z=(-3−3i,−1−3i,−2−2i,−3−2i), the sum is zero, the in-circle determinant translated to the first vertex is 2 and σ(0)=(-19−7i)/5.
* Straight angles are retained. The regular w=(-2−2i,−2−i,−3,−3−i) has turns (1/30,1/75,0,1/50) and sum 1/6.

## Paper and closing pass, 09:38–09:44

The four-page paper derives the Möbius criterion in both directions, the diagonal test, all scaling and sign formulas and the pole statement. It illustrates the two-root example with the actual coordinates. I fixed two typesetting overflows, rebuilt with Tectonic 0.17.0 and inspected all four Poppler renderings after the clean build. The [build log](verification/tectonic.log) and engine log have no warnings. At 09:42:20–09:43:16 I checked the moving heads and competing PRs again, including the Infinilux side branch. At 09:44:07 the expanded fraction checks and offline priority replay passed. See the closing section of [PRIORITY.md](PRIORITY.md). No independent audit is claimed.
