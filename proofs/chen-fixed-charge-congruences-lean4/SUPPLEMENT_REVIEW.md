# Chen 4.3 · Independent audit of the source supplement

**ENDSTATE_VERIFIED_AIRTIGHT for adding this supplement to the independently approved transport submission.** I verified the [appendix](supplement/Supplement.lean) and [two-page note](supplement/source_supplement.pdf) against the pinned [base](Solution_Full.lean). The [separate transport verdict](AUDIT_ENDSTATE.md) approves exactly that base and its nine-page paper. I relied on that verdict for the modular proof. This audit covers the new interface, its use of that theorem, and the combined replay of the single solution.

The extension adds **16 public theorems and six definitions**. The 112 original results and their dependency reports are unchanged. All 128 reports pass in one elaboration. I found no missing hypothesis, incorrect charge or residue, false control, typesetting defect, or earlier public resolution of 4.3 in the requested checks. Priority is a dated search finding, subject to the limits in section 4.

| Object | SHA-256 |
|---|---|
| Approved base Lean source | `481e421d5cab260dbb04eb20fd607e1acb3bb5ae91689d599520e8603da697c8` |
| Appended Lean source | `badbc786dbffe40a40dd1c186659742e69633b7804ee53ed10290ce102387c13` |
| Base, one newline, supplement | `2e4b2c6034c5dec728a3c03a230a983ec36b37a8ab8dc1c41e8e820917e3e39d` |
| Supplement TeX | `54a204e411510d8856225115746c26c540826f3fb9d9dd27a3e53141875ba2ec` |
| Submitted supplement PDF | `a53ca5b9ca7ca38ba0362476b69c079eb3230937d0f7c45cd54f9c7d0cd78fda` |

## 1. Source and kernel

### What the conjecture quantifies

I read the actual TeX member of the supplied tar, including lines 286–291, 309–317, 343–365, 418–445, 1028–1031 and 1267–1294. I compared [Chen’s current PDF](https://arxiv.org/pdf/2612.44033), pages 2, 3, 4 and 16. The API and submission history still identify v1, submitted 2026-12-27 23:44:21 UTC. The latest [source download](https://arxiv.org/src/2612.44033) decompresses to the supplied archive byte for byte. The archive, extracted TeX and PDF hash to `ef1799b6bf51e654d6962490fd6a991a2162004d22b9c197b8abaec766926b1b`, `7dda8a32f2c59e8e05c01dc5866fe099e78f68d66b719a24caf92ab72f9f06aa` and `337cdb1d47848c5b848f71ee3758ddeb1d7f8b736b54a28251dd402e7f5da419` respectively.

In Theorem 1.1 the possibilities for \(k\bmod p\) are \(1,2\) at 5, \(1,4,5\) at 7, and \(1,5,7\) at 11. They force \(k>0\), \(p\) prime and \(p\nmid 24k\), hence also \(p\nmid 6k\). They permit \(k=1\), composite \(k\) and unbounded \(k\). In Conjecture 4.3 the reference to (4.10) denotes the displayed divisibility. The preceding adjective “noncanonical” describes a different residue, with no inequality assumed in the conjecture itself. For **each** \(\beta\in(k/2+\mathbb Z)\cap[0,k/2]\), **each** integer \(0\le\delta<p\) satisfies

\[
  \left(\forall n\in\mathbb Z_{\ge0},\quad p\mid c\psi_{k,\beta}(pn+\delta)\right)
  \quad\Longleftrightarrow\quad
  \delta=\left[(12\beta^2-2k^2)(24k)^{-1}\right]_p .
\]

The universal quantifier over \(n\) is inside the left operand. The convention at zero and (1.18) include the first term. Chen’s Theorem 1.1 already supplies the positive direction. Proposition 4.1 treats canonical congruences for prime \(k\). Neither excludes a second progression for an individual charge in the general case. The prime-power threshold of 4.2, the \(k=24,p=5\) example, \(k=56,p=13\) and internal congruences are outside this claim.

### Declaration-by-declaration review

Line references are to [Supplement.lean](supplement/Supplement.lean) except where specified. I checked the bodies as well as the printed names.

| Lines | Check |
|---|---|
| 6–25 · `Admissible`, `charge`, `charge_spec` | The rational domain captures every member of the stated coset. From \(\beta=k/2+z\) and the upper bound one has \(-z\ge0\). The difference whose numerator is taken equals this integer, so neither the denominator nor the sign is lost. The lower bound gives \(2j\le k\). |
| 27–40 · `charge_parametrization` | Starting with \(2j\le k\), take \(z=-j\). The two inequalities give admissibility and the first lemma recovers exactly \(j\). Equivalently \(B=2\beta=k-2j\) lies in \([0,k]\) with the parity of \(k\). The bottom endpoints are \(0\) for even \(k\), \(1/2\) for odd \(k\), and \(j=0\) always gives the top endpoint. |
| 43–55 · `delta`, `delta_spec` | The two natural products are cast **before** subtraction in `ZMod p`. The private base facts `eligible_prime` and `coprime` (1329 and 3057) supply nonzero modulus and the inverse of \(24k\). Casting the value back, multiplying by \(24k\) and adding \(2k^2\) gives `Canonical`. `val_lt` provides the strict bound. The algebraic lemma works for arbitrary natural \(j\) with Lean's natural subtraction. Only the subsequent bounded \(j\) has the stated charge interpretation. |
| 57–66 · `canonical_eq_delta` | Subtract the common \(2k^2\) in the congruence, cancel the coprime multiplier, then use both representatives' bounds to get equality. Its converse substitutes the solution. Omitting the range would admit \(\delta+p\). |
| 69–87 · `betaTerm`, `beta_term` | `Nat.cast_sub` uses the proved bound. Thus \(12\beta^2=3(k-2j)^2\) as rationals with a natural right side, proving integrality and nonnegativity before extracting a numerator. |
| 90–98 · `sourceDelta`, `sourceDelta_eq` | The original parameter formula uses the same modular subtraction and inverse. The equality just rewrites the integer term, without asserting invertibility at arbitrary moduli. |
| 101–114 · `sourceDelta_spec` | For any natural solution \(d\), cancellation gives the displayed representative \(=d\bmod p\le d\). The result also proves the congruence and strict upper bound. This is minimality over all nonnegative solutions in (1.14). |
| 121–133 · `chen_4_3`, `chen_4_3_beta` | The first composes both directions of the checked `Transport.chen_43` with representative uniqueness. The second specializes at the bounded charge obtained from admissibility. No auxiliary premise is supplied. |
| 136–150 · `noncanonical_witness`, `unique_progression` | Contraposition of necessity and classical negation of a universal give a genuine existential witness. The reverse implication at the proved least residue supplies existence for unique existence. Necessity pins any other qualifying residue to it. |
| 153–165 · `chen_conjecture_4_3` | The eight disjunctive residue cases, coset and both endpoints are expanded. The left side retains the entire progression for fixed \(p,k,\beta,\delta\). Rewriting `sourceDelta_eq` and applying the bounded theorem gives exactly the statement above. |
| 168–177 · `sourceCoefficient`, `sourceCoefficient_eq` | The integer Laurent exponent is \(+j\) in \(x=\zeta^{-1}\). The two ranges in `Theta.rect X (d+1) d` are \(0,\ldots,d\) and \(1,\ldots,d\) with opposite signs. `Theta.product_layer` at cutoff \(d\) and `Theta.charges_cp` identify its integer coefficient with the natural count. The identity is for the implemented charge even off the admissible domain. Only the admissible domain is used for Chen. |
| 179–186 · `product_progression` | Replacing every coefficient and using `Int.natCast_dvd_natCast` transfers divisibility exactly. The product formulation still assumes admissibility, eligibility and the residue range. |
| 188–203 · `constant_term_control`, `fixed_charge_control` | Ordinary kernel `decide` on closed facts and the approved equivalence prove the first coefficient can be divisible while its progression fails, and that the two charges at \(k=2\) behave differently. Section 2 checks their signs and actual values independently. |

### Reproduction

Run `./supplement/verify.sh` from the repository root. This appends the extension to the original proof in a temporary file and compares all 128 dependency reports, including the unchanged 112-report prefix. It also runs both exact controls and rebuilds the two-page note. The main proof and the extension have separate review records. The original online search caches and local development paths are omitted.
