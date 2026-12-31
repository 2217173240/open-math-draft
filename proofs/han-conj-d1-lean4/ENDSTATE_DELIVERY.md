# ENDSTATE_COMPLETE_LEAN

**Han's Conjecture 2.8 is proved in full.** For the binary Mahler product of every \(\rho\in\mathbb Z[x]\) with \(\rho(0)=1\), \([x]\rho=0\) and \(\rho\equiv 1-3x^2+4x^3\bmod64\), set \(f=(G-1)/x\). Then
\[
 H_n(f)=0\ \Longleftrightarrow\ n=1,\qquad
 \nu_2(H_n(f))=2n-4+E(n)\quad(n\ge2).
\]

| \(n\bmod8\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| \(E(n)\) | 2 | 3 | 0 | 1 | 2 | 1 | 0 | 3 |

The proof changes to monic polynomials in groups of four. For every odd block index the leading entry is initially zero modulo 16. A vector supported on the first coordinates of the preceding blocks computes the entire Schur correction. The previous even block contributes \(2\cdot2^2=8\), while all other terms vanish modulo 16. This gives the two residue classes with excess three.

## Deliverables

- [Self-contained Lean source](Solution_Full.lean) with public results `HanD1.mahler_convergence`, `HanD1.shift_identity` and `HanD1.han_D1`. The definitions use `PowerSeries.expand` and an unordered infinite product. Both polynomial degree and Hankel order are unrestricted.
- [Six-page proof](paper/proof_han_D1.pdf) and [TeX source](paper/proof_han_D1.tex).
- [Research log](WORKLOG.md) with source checks, derivation, experiments and file guide.
- [Executable verification script](verify.sh), [Lean log](verification/lean.log), [Tectonic log](verification/tectonic.log), [test output](verification/checks.txt) and [SHA-256 manifest](verification/SHA256SUMS).

## Reproduction

Run the following from the repository root.

```sh
./verify.sh
```

The script passed under Lean 4.33.1 and Tectonic 0.17.0. The required standalone Lean command passed as well.

```sh
proof="$PWD/Solution_Full.lean"
cd "${FORMAL_CONJECTURES:-$PWD}"
lake env lean "$proof"
```

The compiler printed only the three requested dependency reports. Every report lists precisely `[propext, Classical.choice, Quot.sound]`. The source audit passed. The paper build had zero warnings and no overfull or underfull boxes. Independent Python checks covered 32 signed random lifts, 1,120 exact determinants and 32 full blocks. No computational sample is a hypothesis of the proof.

I verified that [Han's 29 December draft](https://raw.githubusercontent.com/GuoniuHan/mahlerhankel/main/mahlerhankel.pdf) still lists this statement as Conjecture 2.8 on page 274. No prior resolution surfaced in the sources checked. The search cannot guarantee absence of unpublished or unindexed work.
