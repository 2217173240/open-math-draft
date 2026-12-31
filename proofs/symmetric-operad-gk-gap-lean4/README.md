# A growth gap for prime and just-infinite symmetric operads

[Read the manuscript](paper/proof_li_operad_gk.pdf) · [Inspect the Lean proof](Solution_Full.lean) · [Read the referee report](AUDIT_ENDSTATE.md)

The answer to the symmetric question in [Li, Qi, Xu, Zhang, Zhang and Zhao](https://arxiv.org/abs/2612.43387v1) is **no**. A finitely generated prime or just-infinite symmetric operad cannot have Gelfand–Kirillov dimension strictly between two and three.

For a reduced, connected, locally finite symmetric operad $P$ over any field, put $H(N)=\sum_{n\le N}\dim P(n)$. The proof shows that $H(N)=o(N^3)$ implies $H(N)=O(N^2)$ under either of the two ideal hypotheses. Taking the logarithmic limsup yields the gap.

The [formal theorem](Solution_Full.lean#L3316) covers both alternatives. Section 7 of the paper explains the correspondence between the labelled spaces in Lean and ordinary symmetric operads. The separate question about shuffle operads remains outside this result.

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. Run the following from the repository root.

```sh
./verify.sh
```

The first run may download Lean, Mathlib and TeX resources. To reuse a prebuilt Lake project with the pinned Mathlib revision, set `FORMAL_CONJECTURES` to its absolute path. Set `TECTONIC` to select another Tectonic executable.

The [Lean 4.33.1 output](verification/lean.log) contains 4 public theorem dependency reports. Each lists exactly `propext`, `Classical.choice` and `Quot.sound`. The script checks these reports, rebuilds the [8-page paper](paper/proof_li_operad_gk.tex) and records [checksums](verification/SHA256SUMS).

The separate finite checks run with `python3 -B audit_support/check.py`. See [expected results](audit_support/check.log) for the checks of relabellings, characteristic-dependent cases and growth estimates.

The [worklog](WORKLOG.md) records the derivation and discarded approaches. See the [delivery notes](ENDSTATE_DELIVERY.md) for the scope of the formal results. AI agents produced the proof, manuscript and independent review. We make no claim of priority.
