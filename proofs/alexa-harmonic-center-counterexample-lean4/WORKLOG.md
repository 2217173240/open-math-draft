# c99 research record

> This record describes the initial research and tests. Local scripts for exploration, prebuilt environments and cached third-party sources are omitted. The release includes the proof and exact replay.

All clock times below use UTC on 30 December 2026. This track concerns only the higher-dimensional question.

## 09:22–09:27. Reading and priority

I read the source, report, geometric draft, rational code, search protocol and the public Lean sources on disk. The TeX's introduction (line 86) explicitly asserts existence. The abstract and §9 (line 889) also discuss data-independence and uniqueness and leave a geometric characterization open. Equations (3), (7) and (10)–(12), the fan caption and the line following the Schur complement use strictly positive areas, arbitrary real apex value and a second minimization over the kernel. Section 9 does not specify a new domain. The directly analogous interior fan has positive determinant on every oriented boundary simplex. DeepMind uses exactly this in HigherDimPolytopes.lean lines 267–397 and 601–659. See PRIORITY.md for scope, receipts and limitations.

## 09:27. Independent calculation

I did not assume the omitted-pair list. I enumerated all ten triples from the coordinates, testing determinants at both other vertices. Precisely ABC, ABD, ABE and CDE have opposite signs. The remaining oriented triples BED, BCE, BDC, ADE, AEC, ACD all have positive determinants at their two off-plane vertices. All vertex quadruples have nonzero determinant. The origin sees each oriented face strictly. Its cone volumes sum to 9/64.

I solved the three spoke equations directly with scalar triple products. For each row let a be the gradient at apex (0,0), n the difference of this and the gradient at (0,1), w the origin volume fraction, s = 1 - n·p and b = u - a·p. Then n·v = 1 and a·v = h on the three base vertices. The unique cone gradient is a - (b/s)n, with cone volume (9/64)ws. This avoids any sign restriction on lifted coordinates. Subtract the tangent affine form at b/s = r from this row's normalized energy. The remainder is w |n|² (b-rs)²/s. Directly solving on the five noncollapsed cones at the candidate limit determines r. Only the collapsed BED cone needs a choice, r = 1/2. The six affine forms sum to 2534/195 + (782/585)(1-8x). This coefficient is with raw slack 1-8x, not volume fraction.

The segment from the facet point to the origin, lifted toward 1/2, gives s ≥ t and b-rs = t(1/2-r). Thus the upper excess is at most (52/3 - 2534/195)t = (282/65)t. The trial lift is generally not the minimizer. At the origin the minimizing lift is 51/104 and the normalized energy is 901/52. I separated trial and optimum in witness.py. Its independent rational checks are in witness.log. In the alternative model allowing a collapsed cone with prescribed boundary trace the five remaining contributions sum to the infimum exactly.

## Reproduction

Run python3 -B witness.py. The calculation only uses the standard library. The priority delta is linked to read-only, dated archives and is independent of the mathematical replay.

## 09:28–09:45. Formal derivation and checks

The formal proof treats points as triples of real coordinates and defines the physical energy set directly by six affine interpolation systems. Triples oriented as in the table give the exact determinant factor 27/32. A maximal proper supporting vertex set omits at least one point from each side of the relation. All six complements are realized by affine slacks, proving completeness of the table. Conversely, if every slack is nonnegative, choose a lifted value u between the largest of 4x+y and −8x−2y and the smallest of 1−4x+y and 1+8x−2y±2z. The five resulting coefficients in inverse_mix are nonnegative and realize the point. Strict slack gives an open interval and positive coordinates. This recovers both the closed convex hull and the strict domain, without assuming a particular interior triangulation of the original five vertices.

The adjugate identity is used concretely in nonsingular. The direct gradient formula solves the three spoke equations and uniqueness permits arbitrary chosen gradients in the physical result. For energy per unit volume, completing the square eliminates the free lift before minimizing over locations. Every remainder is nonnegative. In fact its coefficient is w|n|²/s ≥ w²|n|² ≥ 1/4 since ws ≤ 1. The AC, BD and BE residuals together with the first slack control all four coordinates. For tolerance ε, only_at_facet uses η = min(ε/10, (ε/10)²/4) as the excess-energy tolerance. The same argument with compatible zero slacks proves exact uniqueness for the relaxed problem.

The general calculation uses inward unit normals, tangential affine traces and all joint variables. Each cone contributes w (A² s + m²/s) with s its height, w its base area divided by dimension, m the difference from the trace extension and A the tangential gradient norm. A finite displacement gives exactly a linear term plus a sum of squares over positive slacks. At an interior minimum a strictly negative linear direction is impossible because a small common step keeps every slack above half its old value. The algebraic proof uses a finite-set induction for this step. Equality of all force coordinates and the incidence equations is therefore both necessary and sufficient. The coordinate specialization verifies Euclidean gradient norm, spoke equations and the two balance laws. The paper additionally gives a geometry-only height selection, convex dual test and conditional uniqueness argument via supporting planes evaluated on one-hot lifts.

The first bounded attempt to acquire the shared Lean lock expired after four minutes. I used small, one-thread component diagnostics to fix an unresolved finite inequality, normalization warnings and the order of finite-sum expansions. The full 29-result replay passed under the lock at 09:41:37. The final, stronger 31-result replay, including inward-normal geometry, passed under the same lock at 09:45:24. No linter suppression or nonstandard proof dependencies were used. The six-page TeX paper compiled with cached resources only. I inspected the rendered pages and checked the final two logs after minor wording edits.

## Variants and failed shortcuts

* The trial lift u = 1/2 at the origin has normalized energy exactly 1/156 above the true minimum there. Thus the trial ray alone does not identify the minimizing lift.
* Setting the free collapsed reference fraction r_AC to 0 or 1 leaves a coefficient of −256/9 or 256/9 on u in the affine lower bound. Either choice fails to give the required uniform lower bound from that support. The midpoint cancels u exactly.
* Dropping vanishing cones while leaving incompatible values free gives a different problem. At the prescribed vertex C, the correct value 0 gives 34 after deletion. Replacing it illegally by 1 gives 34/3, strictly below 2534/195. One cannot infer the closed theorem by blindly evaluating a rational expression with division by zero. The separate Lean predicate compatible enforces the trace on every collapsed cell. See [variants.py](verification/variants.py) and [exact output](verification/variants.log).
* A dual maximizer gives a linear feasibility test only together with the active-vertex condition. The paper explicitly verifies equality of the lower affine function on all vertices before drawing the conclusion. Positive-volume nonattainment and closed trace attainment do not contradict conditional strict uniqueness.

The closing [priority record](PRIORITY.md) gives the updated branches and remaining archive limitations.
