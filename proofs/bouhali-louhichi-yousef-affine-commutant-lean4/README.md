# The right-terminating commutant of a biharmonic Bergman symbol

[Read the six-page proof](paper/proof_bouhali_toeplitz.pdf) · [Inspect the Lean file](Solution_Full.lean) · [Read the referee report](AUDIT_ENDSTATE.md)

For every integer $m\ge3$ and every bounded analytic function $g$ on the unit disk with $g(0)\ne0$, put $\phi(z)=z^m+|z|^2\overline{g(z)}$. A bounded right-terminating symbol $f$ commutes with $\phi$ in the Toeplitz sense exactly when $f=\alpha\phi+\beta$ almost everywhere for some complex constants $\alpha$ and $\beta$.

This is the [affine commutant conjecture of Bouhali, Louhichi and Yousef](https://arxiv.org/abs/2612.43333v1). Right-terminating means that all sufficiently high angular Fourier modes vanish almost everywhere.

The [formal endpoint](Solution_Full.lean#L6135) uses disk functions and the matrix of Bergman projection in monomial coordinates. It checks the projection entries using normalized area in polar coordinates. The correspondence with commutation of bounded operators uses density of polynomials, as explained in the manuscript. The file also checks the rational enclosures needed to eliminate the exceptional case $m=3$, $N=5$.

## Reproduction

Install Git, [Elan](https://github.com/leanprover/elan), Tectonic 0.17.0, Python 3.9 or newer and `shasum`. From the repository root, run

```sh
./verify.sh
```

The verifier regenerates the integer witnesses and checks that the [module sources](modules/) assemble to the published Lean file. It then runs Lean 4.33.1, checks [208 theorem dependency reports](verification/lean.log), performs a [separate rational interval calculation](certificate.py), and rebuilds the [paper](paper/proof_bouhali_toeplitz.tex). The Lean proof imports only Mathlib and has no Python dependency.

The first run may download Lean, the pinned Mathlib cache and TeX resources. Set `LEAN_PROJECT` to an absolute path to reuse a prepared Lake environment. Set `TECTONIC` to select a compiler and `TECTONIC_OFFLINE=1` to require cached TeX resources. The optional exploratory program `probe.py` uses mpmath. The verification itself uses only the Python standard library.

The [independent Lean checks](audit_support/Bridge.lean) show that the coordinate criterion agrees with operator equality for bounded operators having these entries on a dense monomial system with separating coordinates. They also check the almost-everywhere convention and finite columns. The Hilbert space realization, density of the polynomials and polar change of variables use the classical facts described in the paper. To replay the nine additional dependency checks, run `./audit_support/bridge.sh` after `./verify.sh` in the same environment. These checks are separate from the 208 results in the main proof.

See the [delivery notes](ENDSTATE_DELIVERY.md), [research log](WORKLOG.md), [numerical results](verification/certificate.txt) and [verification summary](verification/status.txt). AI agents produced the proof, manuscript and independent review. We make no claim of priority.
