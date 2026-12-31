# Fixed-charge congruences for generalized Frobenius partitions

[Paper](paper/transport.pdf) · [Lean theorem](Solution_Full.lean#L7525) · [Independent review](AUDIT_ENDSTATE.md)

[Chen’s Conjecture 4.3](https://arxiv.org/abs/2612.44033v1) asks which arithmetic progressions vanish modulo a prime when the charge is fixed. Write $j=k/2-\beta$ with $0\le 2j\le k$. In the following eight cases the answer is exactly the canonical residue.

| Prime $p$ | Allowed residues of $k$ modulo $p$ |
|---|---|
| 5 | 1, 2 |
| 7 | 1, 4, 5 |
| 11 | 1, 5, 7 |

For every $0\le\delta<p$, the [coefficient recurrence](Solution_Full.lean#L64) satisfies

$$
\bigl(\forall n\ge0,\ p\mid c_{k,j}(pn+\delta)\bigr)
\quad\Longleftrightarrow\quad
24k\delta+2k^2\equiv3(k-2j)^2\pmod p.
$$

Chen’s Theorem 1.1 supplies the canonical direction in the literature. The Lean proof derives [sufficiency](Solution_Full.lean#L5425) and [necessity](Solution_Full.lean#L7505). For necessity, a missing nonzero residue would force missing coefficients at a second cusp. The [transfer argument](Solution_Full.lean#L7459) uses modular forms of different weights at level coprime to $p$. This contradicts a [surviving coefficient](Solution_Full.lean#L1705). Composite values of $k$ are included.

## Original charge and least residue

The [two-page supplement](supplement/source_supplement.pdf) converts the recurrence into Chen’s original half-integer charges, the least residue and the [signed Laurent-product formulation](supplement/Supplement.lean#L179). It adds 16 theorems to the unchanged base. Run `./supplement/verify.sh` to check [all 128 reports together](supplement/expected.txt). See the [separate review](SUPPLEMENT_REVIEW.md).

## Reproduction

With Elan, Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum` installed, run `./verify.sh`. The first build may download Lean, Mathlib or TeX resources. To use a matching prebuilt environment, set `FORMAL_CONJECTURES` to its absolute path. Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` are pinned.

The verifier checks [112 ordered theorem reports](verification/lean.log), runs the [exact controls](verification/countercheck.py) and rebuilds the nine-page paper. [The proof map](ENDSTATE_DELIVERY.md) and [research log](WORKLOG.md) cover the source and prior work. AI agents produced the proof, paper and review. No priority claim is made.
