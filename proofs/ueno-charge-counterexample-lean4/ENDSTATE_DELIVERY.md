# DISPROVED_LEAN · Ueno Conjecture 7.4

The inequality in [Ueno, arXiv 2612.46238v1](https://arxiv.org/abs/2612.46238v1), lines 3481–3488 of the supplied TeX, is false. The same statement appears in [Zenodo v1.2.0](https://doi.org/10.5281/zenodo.25311367). The counterexample uses a single entire non-persistent Kempe class of a plane near-triangulation.

| Quantity | Value |
|---|---:|
| Vertices, edges, bounded triangular faces | 68, 196, 129 |
| Counterclockwise outer face | 0, 67, 2, 3, 4 |
| Labelled colorings in the class | 768 |
| Non-full colorings | 192 |
| Full colorings with 0, 2, 4 exits | 384, 192, 0 |
| Directed single exchanges | 6720 |
| CHARGE left side | 192 |
| CHARGE right side | 768 |
| Slack | −576 |

The starting coloring is non-full with boundary word 03023. The full fraction is 3/4. This disproves CHARGE without contradicting the separate gap bound. No distance restriction enters the count.

## Witness and proof

Start from [Righi's 67-vertex triangulation](https://doi.org/10.5281/zenodo.25365237), remove its vertex 0 and subtract one from all remaining labels. Add vertex 66 adjacent to 0, 1, 2 and then vertex 67 adjacent to 0, 66, 2. Draw both additions successively outside the disk. Read [the paper](paper/charge.pdf) or its [standalone TeX](paper/charge.tex) for the extension lemma and a separate explicit finite proof. The paper specifies the full embedded graph by 128 triangle attachments and gives all six pair columns for each of 32 color-name orbits.

[Solution_Full.lean](Solution_Full.lean) directly proves the concrete counterexample on the enlarged disk. No theorem about Righi's class or Ueno's reductions is assumed. The general extension lemma in the paper explains the construction and is separate from the formal proof.

- `Triangulated` is a constructive combinatorial embedding by attaching triangles to one or two consecutive boundary edges. Each attachment checks freshness of the new vertex or edge. The formal statement only needs this sufficient family of genuine disks, since it is refuted by one such disk. There is no assumption that all disks admit this construction.
- `Chain` and `Component` use unrestricted finite paths in the two-color induced graph. Four ordered bitsets encode the labelled color classes. The theorem `move_symmetric` proves reversibility.
- `graph_triangulated` checks the construction against the explicitly listed graph. `seed_properties` proves properness and non-fullness.
- `class_enumeration` identifies a duplicate-free list with the entire reflexive transitive closure. `all_exchanges` identifies each member's duplicate-free neighbor list with every raw exchange and every proper move, and proves closure.
- `exact_counts` evaluates set cardinalities, and `UenoCharge.counterexample` proves the negation of the proposed universal bound.

## Replay

Run `./verify.sh` from this directory. The [release instructions](README.md#reproduction) describe the pinned Lean environment. The verifier regenerates the graph, checks the printed and formal certificates, invokes the kernel and rebuilds the manuscript.

- [Lean output](verification/lean.log), [version](verification/version.txt), [direct enumeration](verification/witness.log).
- Run `python3 paper/check_certificate.py` to replay just the printed certificate using only the TeX file.
- Run `./paper/build.sh` to rebuild and check the four-page PDF. See [Tectonic output](verification/tectonic.log) and the regenerated TeX log.
- [WORKLOG.md](WORKLOG.md) records derivations, experiments, priority checks and limitations. The original graph is credited to Michael Amor Righi, with [license](prior/Righi-LICENSE) and [source data](prior/witness67.txt).

These are the solver’s checks. See the [separate referee report](AUDIT_ENDSTATE.md) for the independent review.
