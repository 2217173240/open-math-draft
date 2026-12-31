# Prescribed edges in odd spanning trees of clique extensions

[Paper](paper/odd-spanning.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

[Chen, Zhang and Li’s Problem 6.3](https://arxiv.org/pdf/2612.42630v1#page=29) asks when every edge in every permitted attachment of a graph $H$ to a clique of size $k$ belongs to an odd spanning tree. Each prescribed edge may use a different tree.

The [criterion](Solution_Full.lean#L777) builds a catalogue of allowed labels and parity constraints from the clique, the outside graph and the chosen edge. A sum of sets of binary vectors detects whether any attachment escapes the entire catalogue. The test applies for every $k\ge2$ with $k+|V(H)|$ even. Without pruning, the choice of a failed row for each catalogue entry can give a **doubly exponential** search. No running-time bound is needed for the characterization.

## Reproduction

Run the following from the repository root with [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum` installed.

```sh
./verify.sh
```

The first build may download Lean, Mathlib and TeX resources. To reuse a matching Lake environment, set `FORMAL_CONJECTURES` to its absolute path. The package pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The [independent audit](AUDIT_ENDSTATE.md) compared 45,024,887 labelled family members through eight vertices, including odd orders as negative controls. The proof covers arbitrary finite orders.

The verifier checks the [four public Lean results](verification/lean.log), reruns the [Python tests](countercheck.py) and rebuilds the six-page paper. Checks include 19,060 allocation cases, 8,771 graphs with general attachments and 634 tests of each catalogue rule up to relabeling.

The [formal equivalence](Solution_Full.lean#L783) uses the directed catalogue in Sections 4–5. The undirected forest rule in Section 3, the shortcut for clique edges and the large-clique corollary are separate proofs in the paper. See [the search record](PRIORITY.md) for the limits of the literature review.

The [delivery notes](ENDSTATE_DELIVERY.md) and [research log](WORKLOG.md) describe the scope and supporting checks. AI agents produced the proof, paper and independent review. No priority claim is made.
