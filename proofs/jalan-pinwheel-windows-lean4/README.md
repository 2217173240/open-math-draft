# Exact density thresholds for finite pinwheel windows

[Paper](paper/windows.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

For every positive window size $N$, the maximum density of a list that fails to cover the window is given by an exact rational algorithm. It attains the bound $\Phi(1)-\Phi(N)$ exactly at powers of two, including 1. This answers both parts of [Jalan Problem 1](https://arxiv.org/pdf/2612.45509v1#page=9).

The [Lean theorem](Solution_Full.lean#L1691) proves the algorithm and equality criterion. Weighted halving from $N\ge32$ reduces the computation to a finite base. The shorter expression in the paper uses a separate finite calculation, with exceptions at 6, 7 and 12 through 15. That simplification lies outside the Lean proof.

## Reproduction

Run the following from the repository root with [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0, a C++17 compiler and `shasum` installed.

```sh
./verify.sh
```

The first build may download Lean, Mathlib and TeX resources. To reuse a matching Lake environment, set `FORMAL_CONJECTURES` to its absolute path. The package pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier checks [76 dependency reports](verification/lean.log), checks [910 calendars](check_scale.py), reruns the [Python](evaluate.py) and [C++](residues.cpp) calculations and rebuilds the nine-page paper. Run `python3 evaluate.py 1000000` for an example of the short formula and a maximizing list.

The [MIT notice](LICENSE-AFTD) covers the AFTD certificate code. See [prior work](PRIORITY.md) for the separate distinct-period results and the earlier use of these weights by [Haobo Ma and Wenlin Zhang](https://doi.org/10.5281/zenodo.25610209).

The [delivery notes](ENDSTATE_DELIVERY.md) and [research log](WORKLOG.md) describe the scope and supporting checks. AI agents produced the proof, paper and independent review. No priority claim is made.
