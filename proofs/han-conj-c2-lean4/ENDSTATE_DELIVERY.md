# ENDSTATE_COMPLETE_LEAN

**Han’s Conjecture 2.6 is proved for the full polynomial class and all positive orders.** The source is [Guo-Niu Han, arXiv:2612.42464v1](https://arxiv.org/abs/2612.42464v1), final Conjectures section, label `conj:C2`.

Let \(\rho\in\mathbb Z[x]\), \(\rho(0)=1\), and \(\rho\equiv1-2x-x^2\pmod {16}\) coefficientwise. Let \(G=\prod_{k\ge0}\rho(x^{2^k})\) and \(f=(G-1)/x\). Then
\[
 H_n(f)\ne0,\qquad \nu_2(H_n(f))=n-2+E(n)\qquad(n\ge1),
\]
where \(E(0),\ldots,E(5)=2,2,0,1,0,2\) and \(E\) has period six.

## Proof

The cubic \(T=z^2(z+1)\) makes the reduced moment calculation close on nine residue rows. The continuants \(S_0=0,\ S_1=1,\ S_{j+2}=TS_{j+1}+S_j\) give a monic basis in which the binary Gram matrix splits into alternating blocks of orders two and four. For each incomplete block, elimination of the earlier blocks preserves all diagonal entries modulo eight. Computing the exceptional entries gives all six exact valuations. The proof also explains why removing one bit of precision fails. The polynomial \(1-2x-x^2+8x^9\) has \(H_5=122560\) of valuation six, whereas the target value would be five.

## Reproduction

Run `./verify.sh` from this directory. The verifier checks the Lean source, runs the specified `lake env lean` command, checks all public theorem dependencies, recomputes the state table and arithmetic tests, builds the paper, rejects TeX warnings and records hashes. The script passed on this machine.

| Artifact | Contents |
| --- | --- |
| [Solution_Full.lean](Solution_Full.lean) | Self-contained Lean 4.33.1 proof with mathlib imports |
| [Proof paper](paper/proof_han_C2.pdf) and [TeX source](paper/proof_han_C2.tex) | Five-page proof, transition table and sharpness example |
| [WORKLOG.md](WORKLOG.md) | Source and literature checks, derivation, rejected approaches, formalization details and reproduction record |
| [verify.sh](verify.sh) | Executable one-command verification |
| [states.py](states.py) and [experiment.py](experiment.py) | Independent certificate generation and exact checks on 11 polynomials through degree 25 |
| [Lean output](verification/lean.log), [arithmetic output](verification/experiment.log), [finite table](verification/states.log), [build output](verification/tectonic.log) and [hashes](verification/SHA256SUMS) | Recorded verification evidence |

The four public theorems are `HanC2.product_converges`, `HanC2.shifted`, `HanC2.allowed_iff` and `HanC2.han_C2`. Each reports exactly `[propext, Classical.choice, Quot.sound]`. The final theorem uses `n + E n - 2` for natural-number arithmetic, which gives one at \(n=1\). Lean and Tectonic emitted no warnings. The 528 exact determinant checks are independent of the kernel proof.

The configured Lean checkout supplied the environment. No source was edited there. The release uses Tectonic from PATH by default. Other installations can set `TECTONIC` and `FORMAL_CONJECTURES_DIR`. I found no earlier solution in the literature search. Publication priority cannot be guaranteed by search. No proof or verification work remains pending.
