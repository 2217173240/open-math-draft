# Chebotarev’s Conjecture 1 is true

The proof covers every integer \(n\ge5\), \(m\ge1\) with \(2(m+1)<n\), every integer \(2\le j\le n/2\) and every real \(\tau\in[\tau_m^*,1]\). It proves both original complex denominators are nonzero and
\[
                      c_j(\tau)+c_{n-j}(\tau)\le0 .
\]
Both endpoints and the even midpoint are included. The source is [Chebotarev, arXiv:2611.02249v1](https://arxiv.org/abs/2611.02249v1), Theorem 7 and Conjecture 1. The [work log](WORKLOG.md) records the primary TeX transcription and the earlier [issue 26086](https://github.com/the-omega-institute/trureturing/issues/26086#issuecomment-6604804987) reduction.

## Deliverables

| File | Contents |
|---|---|
| [Solution_Full.lean](Solution_Full.lean) | Standalone Lean 4.33.1 proof with one import, `Mathlib` |
| [Proof PDF](paper/proof_chebotarev_harm.pdf) and [LaTeX](paper/proof_chebotarev_harm.tex) | Five-page proof and equality criterion |
| [verify.sh](verify.sh) and [sources.sha256](sources.sha256) | Rebuild, source checksums and diagnostics checks |
| [lean.log](lean.log), [Tectonic output](paper/build.log) and [TeX log](paper/proof_chebotarev_harm.log) | Compilation evidence |
| [endpoint.py](endpoint.py) | Exact cyclotomic checks of the six examples and numerical verification of the analytic derivatives |

## Proof and scope

After rotating each quotient, a common displacement \(t\) appears in both real parts. The paired numerator at the threshold contains an exact factor \(t^2\). Equation (8) of the paper completes the square for the entire interval. Its remaining term is controlled by a quadratic discriminant bound, a two-step sine recurrence and a tangent inequality. No finite enumeration enters the proof.

The definitions `mu`, `F`, `denominator`, `c` and `tauStar` are in lines 544–561 of the Lean file. The theorem `Chebotarev.c_harm_full` at line 795 includes both nonzero denominators. The theorem `Chebotarev.c_harm` at line 864 gives exactly the requested inequality. The paper also derives the equality criterion and the strictly negative derivative at each exceptional zero. Those refinements are outside the two Lean theorem statements.

## Reproduction

The complete verification run exited 0 on 2026-12-30. The five recompiled PDF pages matched the inspected renders byte for byte.

Run `./verify.sh` here. It checks the pinned sources, runs the examples, checks the Lean version and imports, compiles the standalone file and requires exactly these two reports.

```text
'Chebotarev.c_harm_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'Chebotarev.c_harm' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The script then runs Tectonic with retained logs and rejects errors, warnings and box diagnostics. It requires Python 3, `shasum`, Lake and Tectonic. By default it uses the supplied prebuilt Mathlib project at `../../../../left-to-solve/open-math-agents/.oma/formal-conjectures`. Set `FORMAL_CONJECTURES` for another checkout. This machine uses a local Tectonic 0.15.0 executable under `.tools` since the system path lacked Tectonic. A copy of the source elsewhere can use Tectonic on the path or set `TECTONIC` to its executable. No external submission was made.
