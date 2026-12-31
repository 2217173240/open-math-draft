# ENDSTATE_COMPLETE_LEAN

**Han's Conjecture 2.1 (A1) is proved in full.** The kernel-checked main result is [`HanA1.han_conjecture_A1`](Solution_Full.lean#L591) in Lean 4.33.1. The supplied [problem statement](SPEC.md) is unchanged.

For every integer polynomial $\rho$ with constant coefficient $1$, every power of two $m=2^r\ge4$, every $t,u\ge1$, all odd integers $a,c$ satisfying the given coefficientwise congruence modulo $2^{t+u+1}$, and every $n\ge1$, the formal result gives
\[
 \nu_2(H_n(G))=t(n-1)+u\min(\|n\|_m,\|n-1\|_m).
\]
The odd-factor theorem proves nonvanishing directly. There is no bound on the degree, the parameters or the determinant order.

## Why the formula holds

After dividing each $g_d$ by $2^{t+u[m\nmid d]}$ for $d>0$, its parity detects exactly the powers of two. Row and column weights on opposite halves of the residue interval give a lower bound on all Leibniz terms. Exactly one permutation fixes zero and maps each positive index to a positive index, possibly itself, so that the two indices sum to a power of two. It attains the bound, and every other normalized term is even. This proves the formula without cancellation and explains stability under all permitted perturbations.

## Files

| File | Contents |
|---|---|
| [Solution_Full.lean](Solution_Full.lean) | Self-contained proof in one file using mathlib |
| [Proof PDF](paper/proof_han_A1.pdf) and [source](paper/proof_han_A1.tex) | Three-page mathematical argument with references |
| [WORKLOG.md](WORKLOG.md) | Source review, novelty search, hypotheses, derivation, discarded routes and verification history |
| [verify.sh](verify.sh) | Executable one-command verifier |
| [sanity.py](sanity.py) | Reproducible independent integer recurrence and Bareiss checks |
| [Verification log](logs/verification.log) and [TeX engine log](paper/proof_han_A1.log) | Recorded successful run and compiler diagnostics |

## Verification

From this directory run `./verify.sh`. The recorded run exited **0**. The verifier checks the forbidden tokens, compares all five public theorem reports with the exact permitted dependency list, rejects additional Lean diagnostics, tests 1,808 leading determinants and rebuilds the paper with `tectonic --keep-logs`. The PDF and TeX log were inspected. All generated artifacts are inside this directory.

The direct Lean invocation, using the requested existing mathlib project, is

```sh
cd /Users/duanhe/Desktop/tokenmaxxing/left-to-solve/open-math-agents/.oma/formal-conjectures
lake env lean /Users/duanhe/Desktop/tokenmaxxing/research/math/conjectures/c29_han_A1/Solution_Full.lean
```

The five public theorems respectively establish the exact stable-product identity, the Mahler recurrence, the odd factorization, the conjectured valuation and the perturbation result. The recorded output is

```text
PASS: forbidden-token scan and 5 public theorem reports.
Lean (version 4.33.1, arm64-apple-darwin24.6.0, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
0df444a360eaa60ab8c11dca51a86af692955474
'HanA1.coeff_G_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'HanA1.mahler_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'HanA1.hankel_odd_part' depends on axioms: [propext, Classical.choice, Quot.sound]
'HanA1.han_conjecture_A1' depends on axioms: [propext, Classical.choice, Quot.sound]
'HanA1.hankel_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS: Lean compiled without warnings. All five dependency sets match.
PASS: 1808 exact leading Hankel determinants, 8 trinomials and 24 perturbed polynomials of degree 137.
note: Running TeX ...
note: Rerunning TeX because "proof_han_A1.aux" changed ...
note: Running xdvipdfmx ...
note: Writing `proof_han_A1.log` (9.580078125 KiB)
note: Writing `proof_han_A1.pdf` (59.0908203125 KiB)
note: Skipped writing 1 intermediate files (use --keep-intermediates to keep them)
Pages:           3
Page size:       595.28 x 841.89 pts (A4)
File size:       60509 bytes
PASS: Tectonic compiled the paper without warnings.
PASS: all checks completed.
```

## Attribution and scope

[Han's preprint](https://arxiv.org/abs/2612.42464) states the target as an open family and handles the earlier $m=4,t=u=1$ case in Part A. The dyadic permutation is classical, as in [Cigler's proof of Theorem 2.1](https://arxiv.org/pdf/1803.05164#page=6). It is proved again in the formalization. I found no prior proof of the entire valuation law in the sources searched. Absolute priority cannot be certified by a search. No mathematical or formal verification step remains pending.
