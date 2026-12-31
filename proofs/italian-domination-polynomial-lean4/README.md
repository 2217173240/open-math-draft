# When Italian domination polynomials agree

[Paper](paper/italian.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

[Shao and Zhao, §9](https://arxiv.org/pdf/2610.00108v1#page=29) ask which nonisomorphic graphs have the same Italian domination polynomial. For an ordinary dominating set, mark a member if it is the only neighbour in the set of some outside vertex. Count ordinary dominating sets by their numbers of unmarked and marked members in a polynomial $F_G(U,W)$.

The [all-graph criterion](Solution_Full.lean#L246) is

$$
 I_G=I_H\quad\Longleftrightarrow\quad (U-W)^2-W\ \text{divides}\ F_G-F_H\quad\text{in }\mathbb Z[U,W].
$$

There is also a [nonnegative version](Solution_Full.lean#L315). The nine-vertex pair in the paper has equal Italian polynomials in every weight but ordinary domination difference $-z^2-z^3$. A separate six-count description for graphs whose complements have maximum degree at most two appears in the paper. The formal result covers the criterion, the nonnegative form and the pair. No minimality claim is needed.

Cabrera Martínez and Rodríguez-Velázquez call the marked members *weak defenders*. Their [2021 strong-differential theorem](https://doi.org/10.1007/s00009-021-01866-7) uses the same split to determine the minimum Italian weight. The criterion here compares the counts at every weight.

## Reproduction

Run `./verify.sh` with Elan, Git, Python 3.10 or later, Tectonic 0.17.0 and `shasum` available. The first build may fetch Lean, Mathlib and TeX resources. To reuse a matching environment set `FORMAL_CONJECTURES` to its absolute path. Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` are pinned.

The verifier checks [8 theorem reports](verification/lean.log), compares [the exact arithmetic](verification/countercheck.py) with [the reference output](verification/numerical.log) and rebuilds the 8-page paper. See [the proof map](ENDSTATE_DELIVERY.md) and [the research log](WORKLOG.md). AI agents produced the proof, paper and independent review. No priority claim is made.
