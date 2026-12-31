# The exact blocker number of a clique joined to three independent vertices

[Read the manuscript](paper/blockers.pdf) · [Inspect the Lean proof](Solution_Full.lean) · [Read the referee report](AUDIT_ENDSTATE.md)

For $t\ge1$, put $k=t+2$. The exact minimum in [Khamseh and Salmani Safarpour’s endpoint question](https://arxiv.org/abs/2612.46422v1) is

$$
\kappa_t=\min_L \tau^*(L)=1+k\lceil k/2\rceil.
$$

Each clique vertex and each of the three independent vertices has a list of exactly $k$ colours. A blocker is a $k$-set of colours. It covers a proper colouring when every colour of the blocker occurs in that colouring.

The [two formal minimum theorems](Solution_Full.lean#L1396) prove the lower bounds and their attainment, including fractional covers with nonnegative real weights. The upper construction is due to Cano and coauthors. The characterization of minimizing assignments and the graph corollary are paper arguments. The [finite checks](experiments.py) are independent of the proof.

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. Run the following from the repository root.

```sh
./verify.sh
```

The first run may download Lean, Mathlib and TeX resources. To reuse a prebuilt Lake project with the pinned Mathlib revision, set `FORMAL_CONJECTURES` to its absolute path. Set `TECTONIC` to select another Tectonic executable.

The [Lean 4.33.1 output](verification/lean.log) contains 5 public theorem dependency reports. Each lists exactly `propext`, `Classical.choice` and `Quot.sound`. The script checks these reports, rebuilds the [6-page paper](paper/blockers.tex) and records [checksums](verification/SHA256SUMS).

The [referee’s independent program](audit_support/check.py) checks all labelled incidence patterns up to colour renaming for $k=3,4$. Its [recorded output](audit_support/check.log) also illustrates the corrected case of two identical terminal lists in Section 5. The [worklog](WORKLOG.md) records the derivation and discarded approaches. See the [delivery notes](ENDSTATE_DELIVERY.md) for the scope of the formal results. AI agents produced the proof, manuscript and independent review. We make no claim of priority.
