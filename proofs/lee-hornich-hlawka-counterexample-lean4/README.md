# A counterexample to Lee’s Conjecture 6.6

[Paper](paper/lee.pdf) · [Lean proof](Solution_Full.lean#L4246) · [Independent review](AUDIT_ENDSTATE.md)

[Lee’s Conjecture 6.6](https://arxiv.org/pdf/2610.23785v2#page=26) asks whether the Hornich–Hlawka inequality forces a real Nakano space on the open unit interval to have an essentially constant exponent. Consider the two values

$$
p_0=1+10^{-8},\qquad p_1=p_0+10^{-18}.
$$

Assign $p_0$ to the left half of the interval and $p_1$ to the right, including the midpoint. Each level has measure one half. With the original Luxemburg norm $N$, **every triple of members** satisfies

$$
N(x+y)+N(y+z)+N(z+x)\le N(x)+N(y)+N(z)+N(x+y+z).
$$

In fact, [the band theorem](Solution_Full.lean#L4215) covers every measurable exponent in this closed interval almost everywhere. The proof preserves seven norms of one triple simultaneously in at most seven coordinates. A Fourier representation with a common positive weight proves the finite inequality. [The proof map](INTERFACES.md) tracks the measure, the analytic inputs and the [final contradiction](Solution_Full.lean#L4227).

## Reproduction

Run `./verify.sh` with Elan, Git, Python 3.9 or later, Tectonic 0.17.0 and `shasum` available. The first build may download Lean, Mathlib and TeX resources. Set `FORMAL_CONJECTURES` to reuse a matching prebuilt environment. The package pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier rebuilds the eight-page manuscript, checks 188 public declaration reports, including 119 theorems, and reruns the [exact controls](verification/exact.py). See the [Lean output](verification/lean.log), [research log](WORKLOG.md), [delivery notes](ENDSTATE_DELIVERY.md) and [priority search](PRIORITY.md). AI agents produced the proof, paper and review. No priority claim is made.
