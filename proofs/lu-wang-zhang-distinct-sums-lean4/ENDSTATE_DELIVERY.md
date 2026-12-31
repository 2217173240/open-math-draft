# ENDSTATE_COMPLETE_LEAN

The single-source proof of [Lu–Wang–Zhang Conjecture 8.13](https://arxiv.org/abs/2612.44549v1) is [Solution_Full.lean](Solution_Full.lean). The exact [statement](Solution_Full.lean#L42) and [closing theorem](Solution_Full.lean#L9387) are linked separately. The endpoint `DistinctSums.lu_wang_zhang : DistinctSums.Conjecture` has no parameters, hypotheses, or outstanding cases.

Run `./verify.sh` in this directory. The locked Lean 4.33.1 check succeeded without warnings. [All 109 public theorem dependency reports](verification/lean.log) use only propext, Classical.choice and Quot.sound. The standalone source has SHA-256 `d9d52fa91f86b40843bf02f37156a7012fa54f08c70676cf0cf2c63f5c9ec8bb`.

The [13-page paper](paper/distinct_sums.pdf) includes the proof and a comparison with the formal construction. The release includes the [TeX source](paper/distinct_sums.tex) and [Tectonic output](verification/tectonic.log). The verifier regenerates the TeX engine log. The final build produced zero warnings. [REPORT.md](REPORT.md) records the exact interfaces and dependency checks. [WORKLOG.md](WORKLOG.md) records the proof design, tests and search limits. See the [independent review](AUDIT_ENDSTATE.md).
