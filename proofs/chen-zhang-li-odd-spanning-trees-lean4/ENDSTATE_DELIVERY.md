# ENDSTATE_COMPLETE_LEAN

Chen, Zhang and Li, [Extremal and structural results on odd spanning trees](https://arxiv.org/abs/2612.42630v1), Problem 6.3, p. 29. The full answer is an exact finite structural test for every pair in the question. Without pruning, the choice of a failed row for each catalogue entry can give a **doubly exponential** search. No running-time bound is needed for the characterization.

## Result

For each type of prescribed edge construct a catalogue of outside forests with allowed attachment lists and a vector of parity requirements. Select one failed list or failed parity from each entry. The pair has the required property exactly when **every such selection misses its target vector in the binary sum of the local column sets**, for every mark. The statement in [the paper](paper/odd-spanning.pdf) is Theorem 1, equation (1). It quantifies over neither ambient graphs nor simultaneous attachment patterns.

The key simplification is that even degrees in the outside forest force the used attachments. Components with multiple ports consume the clique's available joins. At most \(2(k-1-\delta)\) ports need individual labels, where \(\delta=1\) for a prescribed clique edge and \(0\) otherwise. Single-port components contribute only parity. After contraction the clique completion reduces to one integer inequality and parity, with a separate connected case. The directed version keeps the marked edge and uses an equivalent allocation of children at clique vertices. The proof constructs that allocation and rules out cycles.

For a quick special test, if \(W\) joins pairs with a common neighbour in \(H\) and \(w\) counts its odd components, every clique mark is safe exactly when \(w<k-2\) for \(k>2\), or \(w<2\) for \(k=2\). For \(k\ge |V(H)|+4\) the whole property is equivalent to absence of an isolated edge component. The main test applies below this threshold as well.

## Formal statement and scope

[Solution_Full.lean](Solution_Full.lean) uses a finite ambient vertex type \(V=D\sqcup X\). Take a clique set \(D\) of cardinality \(k\) and extend the supplied outside graph to \(V\) by putting isolated vertices on \(D\). Only its restriction to \(X\) is used. The quantifier over all crossing relations occurs in [AllEdges](Solution_Full.lean#L459), and [Through](Solution_Full.lean#L116) requires an actual Mathlib spanning subgraph, IsTree, the marked adjacency, and odd degree at every vertex. The equivalence is proved for all finite orders. There is no parity, minimum degree, connectivity or lower-bound premise hidden in the proof.

| Public result in OddExtension | Content |
|---|---|
| [budget_iff](Solution_Full.lean#L272) | Scalar lower bound, even slack and root access characterize integer feasibility |
| [through_iff_viable](Solution_Full.lean#L442) | A single prescribed edge and a forest with no other clique arcs |
| [through_iff_profile](Solution_Full.lean#L691) | Fixed-pattern tree existence and a profile with independent lists and parity |
| [problem_6_3](Solution_Full.lean#L783) | All attachment patterns and marks iff the structural sumset criterion |

The main theorem is verified via the directed catalogue in Sections 4–5 of the paper. The compact undirected generator of Section 3, the clique shortcut, the large-clique consequence and illustrative examples are additional paper arguments. Those extra results have no separate Lean theorem. The order of the two endpoints is immaterial, and the Lean formulation checks both orientations.

## Verification and evidence

Run `./verify.sh` from the repository root. The verifier checks the [four public Lean results](verification/lean.log), reruns the [Python tests](countercheck.py) and rebuilds the six-page paper. Checks include 19,060 allocation cases, 8,771 graphs with general attachments and 634 tests of each catalogue rule up to relabeling. The [work log](WORKLOG.md) records the failed shortcut on the diamond, the two-port bridge on a four-vertex path, repeated labels and clique-cycle tests.

The [self-contained TeX](paper/odd-spanning.tex) and [PDF](paper/odd-spanning.pdf) have been checked against the [Tectonic transcript](verification/tectonic.log) and regenerated TeX engine log. The [priority review](PRIORITY.md) records citation-service failures and incomplete historical archives.

[explore.py](explore.py) supplies the pair-deletion cross-check and also records a rejected heuristic. The proof does not rely on the heuristic.
