# DISPROVED_LEAN · An interior discrete harmonic center need not exist

[Paper](paper/center.pdf) · [TeX](paper/center.tex) · [Lean proof](Solution_Full.lean) · [Replay](verify.sh) · [Checked dependencies](verification/lean.log) · [Priority and limits](PRIORITY.md) · [Work log](WORKLOG.md)

## Result and interpretation

The [introduction, line 86](https://arxiv.org/pdf/2609.00917v1#page=2) of Marc Alexa's [arXiv:2609.00917v1](https://arxiv.org/abs/2609.00917v1) asserts existence in dimension \(d\) with \(d+2\) vertices. [Section 9, line 889](https://arxiv.org/pdf/2609.00917v1#page=15) asks for a geometric characterization. The paper specifies its higher-dimensional extension in prose. I used the positive-volume star obtained by coning the triangulated boundary to a strictly interior point. This is the direct analogue of (3), (7) and (10)–(12), and agrees with the earlier public Lean definition.

The triangular bipyramid with vertices
\[
A=(-1/16,-1/4,0),\quad B=(1/8,1/2,0),\quad C=(-1/16,1/4,0),\quad
D,E=(1/8,-1/2,\mp3/2)
\]
and data \((1,1,0,0,0)\) has volume \(9/64\). The maximal facets are exactly \(BED,BCE,BDC,ADE,AEC,ACD\). There is no boundary triangulation ambiguity. An exact supporting affine expression plus six nonnegative squares proves
\[
 \frac{D(p,u)}{\operatorname{vol}P}
 \ \ge\ \frac{2534}{195}+\frac{782}{585}(1-8p_x)
 \ >\ \frac{2534}{195}
\]
for every interior point and every real inserted value. Along a ray from \(p_\star=(1/8,-1/130,0)\) toward the origin, the reduced energy exceeds the infimum by at most \(282t/65\). All minimizing sequences converge to this point and to \(u_\star=32/65\). It lies strictly within facet \(BED\), with weights \((64,33,33)/130\). The physical infimum is \(3801/2080\).

Allowing closed-hull points and deleting collapsed cones **with the prescribed trace** gives a different answer. The same limiting pair is its unique minimizer. Incompatible free values on collapsed cones can even violate the bound, as [the negative control](verification/variants.log) shows. Conditional uniqueness and data-independence for nonaffine data are consistent with an empty minimizer set.

## Geometric answer

The paper's Theorem 2 gives a necessary and sufficient geometric system using one normal slope per boundary simplex. The weighted slopes sum to zero, the spatial force vanishes, and the corresponding affine graphs must meet over a strictly interior point. Take the unique signed affine dependence of the vertices as the auxiliary heights. Thus the test needs only the polytope and a fixed compatible boundary triangulation. Theorem 3 gives a concave maximization and an active-vertex and linear feasibility test for attainment. The last section proves conditional uniqueness. I make no claim that changing the boundary triangulation preserves the answer, or that arbitrary non-star triangulations are covered.

## What Lean verifies

The proof is self-contained over selected prebuilt Mathlib modules, with no external formalization imported. All declarations below are under HarmonicFan.

| Mathematical step | Public result |
|---|---|
| Full dimension, exposed vertices, supporting facets and nonaffine heights | [span3, exposed, base_incidence, facets, nonaffine](Solution_Full.lean#L107) |
| Oriented volumes, barycentric hull and strict admissibility | [determinant, kernel, volume_sum](Solution_Full.lean#L90), [closed_hull, interior_hull](Solution_Full.lean#L585) |
| Actual affine gradient and lift elimination | [interpolation, unique_gradient](Solution_Full.lean#L222), [square_completion, harmonic_minimum](Solution_Full.lean#L322) |
| Exact gap, path and absence of an interior center | [certificate](Solution_Full.lean#L363), [path_estimate, infimum, no_interior_center](Solution_Full.lean#L448) |
| Every near-minimizer, including arbitrary lifts | [only_at_facet](Solution_Full.lean#L525) |
| Trace-compatible boundary alternative | [relaxed_attainment, relaxed_optimum](Solution_Full.lean#L680) |
| Physical energy set using only spoke equations, with no gradient formula assumed | [physical_strict, physical_infimum, no_least_physical_energy](Solution_Full.lean#L736) |
| Any finite dimension, affine slack and discrepancy formulation | [Balance.geometric_criterion](Solution_Full.lean#L938) |
| Unit inward normals, tangential traces and weighted squared Euclidean gradients | [Balance.spoke](Solution_Full.lean#L994), [Balance.normal_test](Solution_Full.lean#L1064) |

For the general test Lean takes the normal and tangential data of each fixed boundary simplex as input. It proves the spoke equation, the physical energy formula and both directions of the test. The conversion from an arbitrary vertex list to those data, the general co-rank and affine-shift argument, the concave dual procedure and general conditional uniqueness are proved in the paper. The three-dimensional disproof needs none of those general results. The Lean model uses explicit Euclidean coordinates, scalar triple products and barycentric combinations, with the exact finite fan sum as the definition of the physical energy.

## Reproduction and scope

Run `./verify.sh` as described in the [README](README.md). The verifier checks [31 theorem reports](verification/lean.log), compares [the exact arithmetic](verification/witness.py) with [the reference output](verification/numerical.log) and rebuilds the 6-page paper. The [boundary tests](verification/variants.py) compare the conventions. See [the prior-work record](PRIORITY.md).
