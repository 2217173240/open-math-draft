# Tran’s Questions 8.2 and 8.3

**ENDSTATE_COMPLETE_LEAN · two separate classification theorems.** This note records the solver’s submission. The [independent review](AUDIT_ENDSTATE.md) is separate. The priority search did not find an earlier full resolution of either question. It cannot rule out unindexed work.

Paper · [TeX](paper/main.tex) · [Lean source](Solution_Full.lean) · [Replay](verify.sh) · [Lean log](verification/lean.log) · [Work and priority record](WORKLOG.md)

The source is Q. H. Tran, [*Napoleonic triangles on the sphere from similar chord triangles*](https://arxiv.org/abs/2610.21408v1), v1 submitted on 2026-10-15 at 07:24:49 UTC. See [page 14](https://arxiv.org/pdf/2610.21408v1#page=14), [Questions 8.2 and 8.3](https://arxiv.org/src/2610.21408v1) and the [construction](https://arxiv.org/pdf/2610.21408v1#page=4). Both classifications use a positive input determinant and one common direction, \(e=1\) outward or \(e=-1\) inward. Set \(c=\cos\beta\), \(1+p=2c^2(1+x^2)\) with \(p=B\cdot C\), and define \(y,z\) cyclically. Use positive roots and write \(H=x+y+z-xyz\).

## 8.2 · Intrinsic hyperbolic apices

[The source-level theorem](Solution_Full.lean#L1052) is `Tran.question_8_2`. It proves existence and uniqueness on each edge, classifies equality of the three pairwise products and proper equilateral outputs, and gives the coincidence criterion and the non-equilateral output size. The [intrinsic definition](Solution_Full.lean#L399) uses the tangent vectors toward the base endpoints on the future unit hyperboloid. The cosine at the apex is \(2c^2-1=\cos(2\beta)\). There is no upper side bound.

- Equilateral inputs always give equal products. The three apices coincide exactly for an equilateral input, inward choice and \(\beta=\pi/3\).
- A non-equilateral input gives a proper equilateral output precisely for \(c>1/2\), \(eH>0\) and
  \[
  c^2(x^2+y^2+z^2)-2c^3(xy+yz+zx)=(1+c)^2(1-2c).
  \]
  Its common hyperbolic cosine is \(c/(1-c)\).
- [Realization of every retained triple](Solution_Full.lean#L1079) and [existence at exactly the indicated angles for each sign](Solution_Full.lean#L1153) are proved in Lean. The direct examples use \(x=y=t\), with \(t^2=(1+c)/(2c^2)\) outward and that quantity plus four inward. The paper also explains how to obtain open patches of scalene examples by varying the sides. This last local parametrization is a paper corollary. The Lean existence witnesses themselves are isosceles. The classification and reconstruction theorems cover every scalene input.

## 8.3 · Spherical chord apices

[The source-level theorem](Solution_Full.lean#L1403) is `Tran.question_8_3`. The [chord predicate](Solution_Full.lean#L393) uses the ordinary Euclidean differences at \(D,E,F\) on the unit sphere. It proves existence and uniqueness on each edge and classifies equidistance, proper equilateral outputs, coincidence and distinct great-circle outputs. The side condition is equivalent to the [strict arc bound](Solution_Full.lean#L210). [A chord apex on a specified open side forces strictness](Solution_Full.lean#L1450).

- Equilateral inputs give equal products. [Collapse](Solution_Full.lean#L1788) occurs exactly on the diagonal satisfying the principal test below. The [input-only product](Solution_Full.lean#L1342) distinguishes the great-circle value \(-1/2\) from coincidence at \(1\).
- The principal test is \(eH>0\) and \(c^2(x^2+y^2+z^2)+2c^3(xy+yz+zx)=(1-c)^2(1+2c)\). All scalene solutions satisfy it. Off the diagonal it is equivalent to proper equilateral **centres** with negative common product. [The comparison theorem](Solution_Full.lean#L1654) also proves the strict output bounds and failure of centre equidistance on the extra branch.
- Up to cyclic order the remaining possibilities have \(x=y=t\ne z\). They obey [one signed quadratic test](Solution_Full.lean#L1287), equation (4) on page 2 of the paper. [Every retained non-diagonal triple is realized](Solution_Full.lean#L1424). The [output product](Solution_Full.lean#L1820) equals \((1+p-2c)/(2(1-c))\), independently of the chosen root. Properness requires \(p>3c-2\). Equality gives a great-circle triple. The [two-root bound](Solution_Full.lean#L1628) is [sharp even for one fixed sign](Solution_Full.lean#L1868). For \(c=2/3,\ t^2=3/20\) both \(z/t=8/3\) and \(5/6\) work inward, each with product \(-7/15\).

## Model and verification

The formalization uses real Cartesian triples with metric \(\mathrm{diag}(1,s,s)\) for \(s=1,-1\). Pairwise products encode distances, and the three-by-three determinant tests noncollinearity. These are concrete model definitions. No assumption about the constructed point's coordinates appears in either question theorem. The [mixed determinant identity](Solution_Full.lean#L51), [unique projection](Solution_Full.lean#L79), [Gram realization](Solution_Full.lean#L1002), [chord](Solution_Full.lean#L447) and [intrinsic](Solution_Full.lean#L499) equivalences, [restoration of sign](Solution_Full.lean#L589), and [short-radius centre uniqueness](Solution_Full.lean#L1476) provide the geometric bridge. The special-case identification with the earlier centroid construction is explained on page 5. The model is not a formalization of an abstract axiomatic hyperbolic plane.

The [portable check](verify.sh) compares all 111 ordered theorem reports, reruns the [coordinate construction](verification/check_geometry.py) and [root search](verification/root_scan.py), then typesets the seven-page paper. The [README](README.md) lists the prerequisites.

## Priority scope

The refreshed [arXiv page](https://arxiv.org/abs/2610.21408v1) at 2026-12-30 08:46:28 UTC still showed v1. The public heads and corresponding changes include Stone through b818964b, TrureTuring through 568ecec7 and Left to Solve through b672ddfa. The last statement tree check ended at 08:48:07 UTC. Full-text WRS results distinguish edition-level text from catalogue matches. The [worklog](WORKLOG.md) records search aliases, the nine-source gate, inspected false positives, citation throttles and truncations. The earlier equilateral-attachment cases and Tran’s results on centres are credited in the paper. These limits apply to the original submission.
