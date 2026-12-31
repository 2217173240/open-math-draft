# Work log

## Source and parameter check

Read the local Wave 6 Miner B audit and the supplied v1 source `../../ref/papers/2612.42464/source/mahlerhankel.tex`. Lines 14825–14828 use the distance to the nearest multiple. Lines 14875–14878 explicitly say “Let $m=3$ or let $m$ be a power of~$2$”. The proof includes $2^0$ and $2^1$. The standing normalization is $\rho(0)=1$. Lines 7305–7357 derive Theorem C3 by locating the gaps between multiples of $m$ and testing their endpoints. A gap of length greater than two needs more information.

## Exact tests

Ran `python3 sanity.py`. Bareiss elimination checked 10,080 leading determinants of orders 1 through 40 over the integers for 252 inputs, with positive and negative odd parameters and higher-order perturbations. The script tests $t=1$, $u=2,3,4$ first. It also confirmed 30 visible product cross-terms at degree $3m$. They can affect multiples of $m$ but all such pure cross-terms remain supported on multiples of $m$.

## Proof strategy

Retain all pure cross-terms together in a series in $x^m$. Normalize the rows in the first $d$ residue classes and compensate using the last $d$ columns of residue classes, where $d$ is the distance to a multiple. In characteristic two the intact square blocks reduce to a power-of-two Hankel matrix. Each rectangular block leaves one possible free coordinate. Test the remaining equations against its kernel and use cancellation of off-diagonal pairs to obtain the smaller Hankel matrix of order $d$.

## Formal proof

1. Defined the binary sequence as the indicator of $2^k$ for natural $k$. The two shifted Hankel matrices are invertible together by induction. The diagonal of a symmetric quadratic form gives the first coordinate, and splitting the second matrix by parity yields smaller instances. See `both_regular`.
2. Proved the reduced matrix has zero kernel. For each long residue class the paired equations force every coordinate from the initial one. If any initial coordinate is nonzero, its vector serves as a common normalized test vector. In `compressed` the resulting bilinear sums reduce to diagonal sums. The only surviving diagonal term is the zeroth by `diagonal_gap`, whether $m=3$ or $m=2^k$. This yields `reduced_det`.
3. Used integer row and column powers in `scale_entry` and `det_factor` to establish the exact factorization with an odd determinant as quotient. No denominators are needed.
4. Defined the actual infinite product with the coefficientwise topology on integer power series. Proved `product_converges` from the orders of the substituted factors and `f_spec` from the constant coefficient. The finite product induction `finite_layers` and coefficient stabilization prove `product_moment`. This argument allows an arbitrary polynomial perturbation compatible with the stated congruence.
5. Proved `distance_spec` with integer negation and Euclidean remainder. The final theorem `HanC1.conj_C1` uses this exact definition, a coefficientwise integer congruence, a positive order, and the full modulus range. It includes a separate nonvanishing assertion.

## Validation

Compiled `Solution_Full.lean` using the supplied Mathlib project with Lean 4.33.1. The sole import is `Mathlib`. All three printed declarations report exactly `[propext, Classical.choice, Quot.sound]`. Built the four-page paper with Tectonic 0.17.0 using `--keep-logs`. Inspected all pages after rendering with Poppler. A line-width warning in a draft disappeared after moving the corresponding matrix equation to a display.

The final `./verify.sh` replay exited 0 on 2026-12-30. It checked all 10,080 exact determinants, the 30 cross-term examples, the Lean 4.33.1 version and source restrictions, the exact three axiom reports and a fresh warning-free Tectonic build. The four rebuilt PDF pages rendered identically to the visually inspected pages.
