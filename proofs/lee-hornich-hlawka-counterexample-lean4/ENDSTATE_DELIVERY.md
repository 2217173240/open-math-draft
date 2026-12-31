# DISPROVED_LEAN · Lee, Conjecture 6.6

[Monolithic proof](Solution_Full.lean) · [Manuscript](paper/lee.pdf) · [TeX](paper/lee.tex) · [Executable verifier](verify.sh) · [Lean output](verification/lean.log) · Interface and source audit · [Work log and counterchecks](WORKLOG.md) · [Public-source screen](PRIORITY.md)

**The Lean theorem [LeeSolution.disproof](Solution_Full.lean#L4246) proves `¬ LeeTransfer.lee` without premises.** The [source implication](Solution_Full.lean#L841) is Lee's [Conjecture 6.6](https://arxiv.org/pdf/2610.23785v2#page=26). The [pointwise formulation](Solution_Full.lean#L4234) is also refuted, with the member quantifiers and the inequality displayed explicitly.

For Lebesgue measure on the open unit interval, take
\[
 p_0=1+10^{-8},\qquad p_1=p_0+10^{-18},\qquad
 p_*(t)=\begin{cases}p_0&0<t<1/2,\\p_1&1/2\le t<1.\end{cases}
\]
These are exact rationals. The [witness](Solution_Full.lean#L226) is measurable and both levels have measure one half. For **every** real member triple in the original Luxemburg norm the [band theorem](Solution_Full.lean#L4215) gives
\[
 N(x+y)+N(y+z)+N(z+x)\le N(x)+N(y)+N(z)+N(x+y+z).
\]
In fact this holds for every a.e. measurable exponent in the closed band a.e. The [counterexample](Solution_Full.lean#L4227) combines pointwise admissibility, this universal inequality and failure of essential constancy. [Membership and the norm](Solution_Full.lean#L398) use an extended nonnegative integral first. The [real integral test](Solution_Full.lean#L4145) includes integrability at all positive scales.

## Proof and provenance

The parent research note supplied the exact witness and proposed bridge. The four delivered proofs are integrated into a single file, with their [original hashes](verification/provenance.log) and a declaration-level comparison. No public component statement was weakened. The three analytic inputs of [finite_bridge](Solution_Full.lean#L4007) are discharged by density_transform, density_comparison and finiteGauge_inversion. [finite_band](Solution_Full.lean#L4211) is unconditional. The [measurable transfer](Solution_Full.lean#L817) preserves all seven values on one triple including zero forms. The [positive representation](Solution_Full.lean#L4201) has a single weight for all vectors at each positive radius. Neither an embedding of the entire infinite-dimensional space nor an assumption on the seven-dimensional inequality is used.

The local paper follows the compact signed-image transfer, the logarithmic rectangle with Frullani integration, the frequency-dependent dilation with rays at ±π/6, and the common positive weight. It replaces the longer analytic routes in the parent note without altering that note. Both the paper and the formal proof recover the same angular Fourier transform. The paper includes a short direct inversion argument, while Lean invokes Mathlib's inversion theorem after proving its integrability hypotheses.

## Reproduction

Follow [the release instructions](README.md). The single Lean file includes all components. Its SHA-256 is `e17e3e085ed08a981501a7420c7d9cd55e6d086fa2cce8ff4e691980d33db587`. The [188 dependency reports](verification/lean.log) cover 119 theorems, 58 definitions and 11 abbreviations. The [provenance record](verification/provenance.log) identifies the original component sources. The portable build checks the proof directly, using only Mathlib.

## Scope

The [bounded search](PRIORITY.md) found no earlier complete answer in the examined material through 09:06:03 UTC. The nearest public obstructions show failure for other exponent choices. Coverage gaps include capped OMA inventories, a rate-limited reverse citation query, unindexed editions and branch bodies, and archive lag. These limits apply to the original investigation. See the [independent review](AUDIT_ENDSTATE.md).
