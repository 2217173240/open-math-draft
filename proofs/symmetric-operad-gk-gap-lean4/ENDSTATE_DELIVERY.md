# DISPROVED_LEAN

The answer to the symmetric question `que:sym` in [Li et al., arXiv:2612.43387v1](https://arxiv.org/abs/2612.43387v1) is **no** for both prime and just-infinite finitely generated symmetric operads.

For a reduced, connected, locally finite symmetric operad over any field, let H(N) be the sum of the ordinary dimensions of the components of arity at most N. Under finite generation and either ideal hypothesis, H(N) = o(N³) implies H(N) = O(N²). Consequently the extended-real limsup of log H(N) divided by log N cannot lie strictly between 2 and 3.

## Proof and verification

- [Solution_Full.lean](Solution_Full.lean#L3316) contains the final theorem `OperadGrowth.Symmetric.no_intermediate_GKdim`. Its hypotheses use a finite generating set and the disjunction of the ideal-product and just-infinite conditions. The file proves the required reductions.
- [The eight-page paper](paper/proof_li_operad_gk.pdf) gives the mathematical proof. [Section 7 of its source](paper/proof_li_operad_gk.tex) explains the labelled-space coordinates used in Lean and their realization from ordinary collections.
- [WORKLOG.md](WORKLOG.md) records the research, discarded approaches, derivations, local compiler details and commands. [Verification logs](verification/) record the Lean and Tectonic checks.

Run `./verify.sh` from this directory. The [README](README.md) describes the pinned Lake project and optional tool overrides. The proof imports only Mathlib modules.

The standalone Lean command and the complete wrapper both exited 0. The four public results each depend only on `[propext, Classical.choice, Quot.sound]`. Lean and Tectonic reported zero warnings. The eight rebuilt pages matched the reviewed render.

## Scope

This result settles the symmetric one. No claim is made for `que:shuffle`. The literature search found no previous solution, but absolute priority cannot be certified by a search.
