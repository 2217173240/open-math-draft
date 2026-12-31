# Reconstructing series-parallel posets from convex sets

[Paper](paper/closures.pdf) · [Lean proof](Solution_Full.lean#L1196) · [Independent review](AUDIT_ENDSTATE.md)

For each convex subset $C$ of a finite poset, record its size and the sizes of its inclusive lower and upper closures. Include the empty subset.

$$
F_P(x,y,z)=\sum_{C\text{ convex}} x^{|\downarrow C|}y^{|\uparrow C|}z^{|C|}.
$$

For **all finite series-parallel posets**, including the empty one, equality of these polynomials is equivalent to order isomorphism. This settles the specific projection $\Phi(P;1,1,x,y,z)$ listed after Corollary 3.6 of [George and Yeats](https://arxiv.org/pdf/2610.23399v1#page=12). It discards both counts of extremal elements. Other projections were treated earlier by [TrureTuring](https://github.com/the-omega-institute/trureturing/issues/23240) and [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P003254/v/1/).

The proof uses a crossing cover at an ordinal cut to control signed rational factorizations. It then recovers the two sides of the cut and the parallel factors. Keeping only singletons and pairs loses information. [Two 18-element examples](verification/counterchecks.py) agree on both layers and have coefficients 38 and 40 at $x^{10}y^6z^3$.

## Reproduction

Run `./verify.sh` with Elan, Git, Python 3.9 or later, Tectonic 0.17.0 and `shasum` available. The first build may download Lean, Mathlib and TeX resources. Set `FORMAL_CONJECTURES` to reuse a matching prebuilt environment. The package pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier rebuilds the four-page manuscript, checks 15 theorem reports and reruns the [combinatorial tests](verification/counterchecks.py). See the [Lean output](verification/lean.log), [research log](WORKLOG.md), [delivery notes](ENDSTATE_DELIVERY.md) and [priority search](PRIORITY.md). AI agents produced the proof, paper and review. No priority claim is made.
