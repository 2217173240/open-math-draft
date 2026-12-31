# DISPROVED_LEAN · Keller, Conjecture 8.1

**Conjecture 8.1 is false as stated.** The 16-vertex graph has 34 edges, minimum degree three and a connected complement. All 18 admissible ordered pairs fail both constructions, even after arbitrary relabeling. The example and initial obstruction argument came from the supplied Wave 9d lead. I rebuilt the graph, checked it independently of the supplied test program, and formalized the proof. The [independent referee](AUDIT_ENDSTATE.md) also enumerated the critical certificates. No priority claim is made.

[Paper](paper/keller.pdf) · [TeX](paper/keller.tex) · [Lean proof](Solution_Full.lean) · [Reproduce](verify.sh) · [Verification script](verify.sh) · [Work log](WORKLOG.md) · Prior work and limitations

## Result and proof

The [primary source](https://arxiv.org/abs/2612.46338v1) is Thomas Michael Keller, *Vertices of degree three in minimal prime graph complements*, v1, 29 December 2026. I checked [the original TeX](https://arxiv.org/src/2612.46338v1) against the current arXiv TeX. The target is the conjecture on page 14, lines 854–859 of the TeX.

Replace each of \(u_0,w_1\) in the source's \(G_{12}\) by three independent copies. The graph6 encoding in the supplied order is `OFCNGcGA?OA_A_x??Nwdo`. The ten missing edges without a common neighbor consist of the nine cross pairs and \(w_4t\). Restoring any one of them gives a copy of the uncolorable Mycielskian of a pentagon. The last pair has degrees five at both ends. Every possible generating pair must therefore run from one triple to the other.

For each choice, the two other copies on the far side must already be in the certificate. All newly added vertices lie within two steps of the center. Hypothesis (H) in Theorem 5.3 and the definition and attachment of \(W\) in Theorem 5.5 force each of those old far vertices to the center's color in every coloring after the special edge deletion. They cannot be isolated. Every nonisolated certificate vertex has at least three neighbors by edge deletion and recoloring. Hence both copies must use the same three available neighbors. Deleting an edge at one and copying the other's color now contradicts criticality.

## Formal correspondence

| Source content | Lean declarations in [Solution_Full.lean](Solution_Full.lean) |
|---|---|
| Definition 1.1, complement and edge deletion | `MPG`, `MPGC`, `mpgc_iff`, `example_mpgc` |
| Sections 2 and 4, degree, forced colors and far vertices | `deg`, `Critical4`, `Forced`, `Far`, `Admissible` |
| Definition 5.1, the three seed conditions and same-vertex saturation | `Seed`, `Saturation`, `preserve` |
| Theorems 5.3 and 5.5, including the exact set W and the starting coloring | `Start`, `Retain`, `Finish`, `By53`, `By55`, `built_seed` |
| Edge-criticality with possible isolates | `far_old`, `far_forced`, `forced_has_neighbor`, `critical_lower`, `critical_twins` |
| Arbitrary certificate injection, full saturation isomorphism, all orientations | `GeneratedAt`, `image_pair`, `pull_far`, `full_slots`, `no_generation`, `no_construction` |
| Concrete graph and exact finite checks | `exampleGraph`, `myc_forces`, `far_pairs`, `admissible_pairs`, `minimum_three`, `counts` |
| Main disproof and prescribed-pair alternative | `counterexample`, `disproof`, `prescribed_disproof`, `no_pair` |
| Ordinary seeds and relaxed criticality | `self_seed`, `without_criticality` |

The conjecture is formalized with the weakest pair choice. The output may choose a different pair from the one witnessing the premise. The raw impossibility theorem `no_construction` even derives the seed property from the construction instructions, so the exclusion does not rest on supplying that property separately. The injection of old vertices only preserves surviving edges. In Theorem 5.5 the fresh leaf lies in the final star, sees all of W, and all later vertices see a leaf. Further optional edges are allowed in both constructions.

## Scope

- Both the graph-level and prescribed-pair versions fail. Requiring vertex-criticality in addition to edge-criticality cannot rescue either version.
- Without the conjecture's criticality restriction, generation always works. For any admissible MPGC take \(K=G+xz\) in Theorem 5.3 and add nothing. The general proof is included in Lean.
- The conjecture allows twins. Requiring a twin-free target or allowing duplication after saturation changes the statement. This witness has the source's generated twelve-vertex graph as its core, so it cannot refute those variants. The answer respects the source's coverage through order 13. No minimality is claimed.
- **Question 8.3 is separate.** This fixed example has three far vertices at each admissible center. It makes no claim about a uniform bound as the order increases.

## Verification and limitations

Run `./verify.sh` in this directory. The final run exited 0 with Lean 4.33.1, no warnings and only subsets of `[propext, Classical.choice, Quot.sound]` on all 15 public theorems. [Lean log](verification/lean.log). The independent [standard-library check](check_graph.py) agreed with the supplied rows, graph6 and Lean masks, and found two 3-colorings modulo renaming. The [graph log](verification/numerical.log) lists every orientation. The four-page PDF was compiled by Tectonic with no warnings and visually checked. TeX log · [Tectonic log](verification/tectonic.log) · [SHA-256 manifest](verification/SHA256SUMS).

I found no prior resolution in the completed checks. [Plotnick's public graph repository](https://github.com/plotnw/minimal-prime-graphs) and the [House of Graphs critical lists](https://houseofgraphs.org/TrianglefreeKChrom) are accessible. I found no public copy of Keller's separate 2026 enumeration and code described in Section 7. I did not request them. Citation indexing was incomplete and some APIs returned errors. PRIORITY.md documents archive access, the earlier MathOverflow example, subject-tree coverage, rate limits and retries. No external archive, search result or additional hypothesis is used by the mathematical proof.
