# ENDSTATE_COMPLETE_LEAN

## Classification

For every algebraically closed field of characteristic zero, every integer n ≥ 7 and 2 ≤ k ≤ n−2, and every n-by-n matrix B with a two-dimensional kernel, the original map (X,Y) ↦ X^k + B Y^k is surjective **if and only if 3k ≤ 2n+2**. Equality is included. Thus all such B work below or on the boundary and none work above it.

The source is [Prachi Saini, Question 6.1](https://arxiv.org/abs/2611.19228), [primary TeX lines 876–885](https://arxiv.org/src/2611.19228v1). The five-page proof and [TeX source](paper/saini.tex) are self-contained. The original dichotomy and decomposition strategy came from the provisional Wave 9e notes. This proof replaces the simultaneous generic choices by finite linear subspace avoidance and handles projected zeros via an exact preimage dimension.

## Checked artifact

[Solution_Full.lean](Solution_Full.lean#L1045) proves `Saini.classification` with `Function.Surjective` on the original pair of square matrices and nullity defined by `finrank F B.mulVecLin.ker`. The proof includes the root constructions, both implications, the arbitrary target split and the transpose bridge. All helpers are private.

Run `./verify.sh` from this directory. The script checks the proof, runs the dimension tests and builds the paper. The final run exited 0 with no warnings on [Lean 4.33.1](verification/version.txt). The [sole printed dependency list](verification/lean.log) is `[propext, Classical.choice, Quot.sound]`. The checked Lean file has SHA-256 `1a724968931e4254525744053887ee49c2a77c7324a214ec82bb313cdc309214`.

The [paper build](verification/tectonic.log) completed without warnings. [Exact auxiliary checks](check_dimensions.py) are recorded in [dimensions.log](verification/numerical.log).

## Priority and scope

The [work log](WORKLOG.md) and search receipts record the nine-platform check, live author sources and tree refresh. A relevant earlier obstruction is [Zweiman's P39](https://github.com/Hwzw/algebra-number-theory-drafts/blob/b84060823a0765d09085c810b809d4e8fbfab21e/papers/P39-matrix-power-counterexamples/manuscript.md). It concerns n=k+1 and a fixed diagonal idempotent, answering the older Saini–Singh question. This lies outside the present exponent range. No prior full answer was identified in the completed searches. The [independent review](AUDIT_ENDSTATE.md) gives additional checks and limitations.
