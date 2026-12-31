# ENDSTATE_COMPLETE_LEAN · Chen 4.3

**The fixed-charge equivalence is proved for all eight classes.** The complete [Lean source](Solution_Full.lean#L7525) checked under Lean 4.33.1 on 30 December 2026, finishing at 09:18:48 UTC. The kernel reported only propext, Classical.choice and Quot.sound across 112 public declarations. The nine-page Tectonic build and the Lean check emitted zero warnings.

## Mathematical result

For \(p=5,7,11\) and the respective residues of \(k\) in \(\{1,2\},\{1,4,5\},\{1,5,7\}\), every \(0\le2j\le k\) and \(0\le\delta<p\), the literal recurrence in the supplied problem satisfies
\[
 (\forall n\ge0,\ p\mid c_j(pn+\delta))\quad\Longleftrightarrow\quad
 24k\delta+2k^2\equiv3(k-2j)^2\pmod p .
\]
This is [Chen’s Conjecture 4.3](https://arxiv.org/abs/2612.44033v1), with \(j=k/2-\beta\). The Lean endpoint is `Chen43.Transport.chen_43`. There are no assumptions on auxiliary orbits, slash comparisons, valuations, coefficient thresholds, or primality of \(k\).

## Where the new argument enters

* [Weight comparison](Solution_Full.lean#L6391) uses a polynomial whose coefficient of degree \(w\) is a genuine form of weight \(w\) at the tame level \(N=24k\). Multiplying exactly the surviving left translates isolates a subgroup. A holomorphic twist by \(\ell^{12}\Delta(\ell\tau)\) for each \(\ell\mid N\) recovers the tame factors. A level-one norm and substitution in a rational function field recover all orientations.
* [Projection transport](Solution_Full.lean#L6503) evaluates this polynomial on the corrected derivatives at \(u^{-1}\) to obtain the class \(au^2\). Every form in this argument has tame level. The period-\(p\) projection itself is never subjected to a prime-to-level theorem.
* [The concrete discriminant family](Solution_Full.lean#L7181) and [pole clearing](Solution_Full.lean#L7360) discharge the hypotheses at the original series. [Actual transfer](Solution_Full.lean#L7459) gives vanishing of the actual scaled S coefficient at every square-related index for every nonzero missing class, in every residue field of the algebraic integers of characteristic \(p\). Under a putative noncanonical congruence, this contradicts [the inherited S witness](Solution_Full.lean#L1705) in [the necessity proof](Solution_Full.lean#L7505). The proof of necessity is independent of sufficiency.
* The source incorporates the [level component](Solution_Full.lean#L2075) and the [canonical component](Solution_Full.lean#L5425), including their original shared material only once. The finite half-weight action, analytic product expansions and the positive direction belong to those components. The nine-page paper contains the mathematical proof, and [the TeX](paper/transport.tex) is standalone.

## Verification and limits

The [portable verifier](verify.sh) checks the single Lean source, the [arithmetic controls](verification/numerical.log) and the nine-page manuscript. See the [kernel output](verification/lean.log) and [Tectonic log](verification/tectonic.log). The [worklog](WORKLOG.md) records the bad-prime counterexamples, proof development, integration and dated priority receipts. The release screen through 09:19:14 UTC found no earlier public resolution of the full target. The latest [author source](https://arxiv.org/src/2612.44033) matched v1. The public Stone result concerns Conjecture 4.2. This bounded screen cannot exclude delayed indexing, unextracted mathematics or uninspected branches. The validation is a solver replay and does not constitute independent sign-off.

The source SHA-256 is `481e421d5cab260dbb04eb20fd607e1acb3bb5ae91689d599520e8603da697c8`. The paper source SHA-256 is `e3f0eff3347b5f458ba2188034f4413eb8681e6b2c90a7e4dc07f55f8b78dbff`.
