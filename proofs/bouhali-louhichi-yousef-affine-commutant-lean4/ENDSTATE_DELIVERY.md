# ENDSTATE_COMPLETE_LEAN

The universal affine commutant conjecture in
[Bouhali, Louhichi and Yousef, arXiv:2612.43333v1](https://arxiv.org/abs/2612.43333v1)
is proved in the supplied Lean environment. For every integer \(m\ge3\)
and every bounded analytic \(g\) on the open unit disk with \(g(0)\ne0\),
the bounded right-terminating symbols commuting with the Toeplitz
operator of \(\phi=z^m+|z|^2\overline{g(z)}\) are exactly
\(\alpha\phi+\beta\) up to almost-everywhere equality.

## Deliverables

| File | Contents |
| --- | --- |
| [Solution_Full.lean](Solution_Full.lean) | Independent single-file proof with only Mathlib imports and all integer witnesses included |
| [Proof paper](paper/proof_bouhali_toeplitz.pdf) | Six-page proof and an independently reproducible rational certificate |
| [Paper source](paper/proof_bouhali_toeplitz.tex) | Tectonic source |
| [verify.sh](verify.sh) | Executable one-command verification |
| [WORKLOG.md](WORKLOG.md) | Derivations, exploratory work, discarded approaches and reproduction instructions |
| [Verification status](verification/status.txt) | Toolchain, results and file digests |
| [Lean audit](verification/lean.log) | The full dependency output of all public theorems |
| [Independent arithmetic](verification/certificate.txt) | Enclosures from the separate Python certificate |

## Formal statement and scope

The endpoint is `Bouhali.Disk.affine_equality` in
[Solution_Full.lean, line 6135](Solution_Full.lean#L6135).
The theorem quantifies over the degree and the analytic function. Both
sides are sets of actual complex-valued function representatives.
The disk is parametrized by squared radius and an angle of period one.
The product measure is normalized area. The proof derives the angular
modes of the target from the Taylor series and recovers arbitrary
bounded symbols by Fourier uniqueness.

`Bouhali.Disk.bergman` gives the unnormalized monomial projection
entries by direct integration. Commutation is equality of the two
matrix products on every monomial. The right-terminating property
makes each column finite. This is the monomial formulation of the
Bergman commutation problem, equivalent to the bounded-operator
formulation by polynomial density. The exact projection identity is
proved by `Bouhali.Disk.projection_entries`.

## Key steps

- Below degree \(m\), the missing matrix entries imply a positive
  weighted averaging system. Its maximum principle leaves only \(m-1\),
  which fails two residue tests with opposite signs.
- Above degree \(m\), continuation to the first omitted input makes
  all Taylor coefficients \(b_j\) for \(j\ge2\) vanish. A second
  continuation excludes every degree above \(m+2\).
- For constant or linear \(g\), vanishing moments and Rolle's theorem
  eliminate the remaining shifts. For \(m=3,N=5,b_1\ne0\), five real
  equations are incompatible. The Lean kernel checks all interval
  witnesses and the infinite-tail estimates. A separate Python
  calculation encloses the final determinant strictly between
  \(0.00002198\) and \(0.00002228\).

## Reproduction

Run the following in the delivery folder.

```sh
./verify.sh
```

The local run passed on Lean 4.33.1 with **208 public theorems**, each
depending on exactly `[propext, Classical.choice, Quot.sound]`.
There were zero Lean diagnostics and zero Tectonic warnings. The
independent rational certificate also passed. No new axiom or unproved
lemma is used. The standalone proof can also be checked directly.

```sh
proof="$PWD/Solution_Full.lean"
cd "${LEAN_PROJECT:-$PWD}"
lake env lean "$proof"
```

For relocation, set `LEAN_PROJECT` to the Mathlib-equipped Lean 4.33.1
project and `TECTONIC` to a Tectonic executable if needed. The
public verifier allows downloads of missing TeX resources. Set
`TECTONIC_OFFLINE=1` to use the cached bundle only.

The literature search found the conjecture stated as open in the cited
preprint and found no prior resolution. It cannot establish worldwide
priority. The [separate AI referee report](AUDIT_ENDSTATE.md) describes the scope of the checks.
