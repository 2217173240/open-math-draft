# ENDSTATE_COMPLETE_LEAN

## Result

For t ≥ 1 and k = t+2, the exact minimum blocker number is **1 + k⌈k/2⌉**. The minimum fractional cover weight across all assignments is the same. Thus no assignment attains the earlier fractional lower bound k⌈k/2⌉.

The model follows the [primary paper](https://arxiv.org/abs/2612.46422v1), especially the definitions at lines 240–310 and the endpoint question near line 1776 of the supplied TeX. A blocker H must be contained in the used colour set R. The clique rows and three independent lists all have exactly k colours. An arbitrary finite palette can be relabelled by natural numbers. Clique colours outside the union of independent lists are unrestricted. An infeasible support contributes no candidate to the least-value statements.

## Verification

Run `./verify.sh` from this directory. The [README](README.md) describes the pinned Lake project and how to select a prebuilt environment. The final run passed with Lean 4.33.1. All five public theorems report only `[propext, Classical.choice, Quot.sound]`. The script also runs the exact finite checks and a warning-free Tectonic build.

| Evidence | Contents |
|---|---|
| [Solution_Full.lean](Solution_Full.lean) | Definitions, direct lower bounds, explicit construction and least-value theorems |
| [Lean output](verification/lean.log) and [version](verification/version.txt) | All five axiom checks and the toolchain |
| [Paper](paper/blockers.pdf) and [source](paper/blockers.tex) | Six-page self-contained argument |
| [Tectonic](verification/tectonic.log) and the generated TeX log | Build logs with zero warnings |
| [Exact checks](experiments.py) and [results](experiments.log) | Reproducible finite tests, without any role as proof premises |
| [Work log](WORKLOG.md) and [search record](PRIORITY.md) | Derivation, dead ends, search coverage and limitations |

The main Lean statements are `Khamseh.exact_blocker_number` and `Khamseh.exact_fractional_number`. The supporting public results are `fractional_lower`, `blocker_lower` and `blocker_upper` in the same namespace. The upper construction is credited to Cano et al. as in Khamseh and Salmani Safarpour.

The paper additionally characterizes equality at the new minimum. The triple intersection must be empty, the independent-list union must have k+⌈k/2⌉ colours, and the clique lists must all coincide with one independent list. The classification and graph corollary have paper proofs only. The two exact minima, including the impossibility of equality at the earlier endpoint, are machine checked.

The bounded prior-art search found no earlier solution. Rate-limited GitHub queries succeeded on retry. See the [independent review](AUDIT_ENDSTATE.md) for the additional checks and their limits.
