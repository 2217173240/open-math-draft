# ENDSTATE_COMPLETE_LEAN

**Yes.** For every transient almost quasi-nilpotent infinite nonnegative matrix in [Savchenko, Section 7](https://arxiv.org/pdf/2612.17583v1#page=15),
\[
  n\bigl(\lambda(M)-\lambda_n(M)\bigr)\longrightarrow+\infty.
\]
The [paper](paper/main.pdf) and [Lean proof](Solution_Full.lean) cover all finite principal sections, including reducible and nilpotent ones. The argument uses neither irreducibility nor a period condition on the infinite matrix.

## Quantitative estimate

Put \(L=\lambda(M)\). If deleting a finite \(T\) leaves intrinsic radius zero, then for every \(n\ge1\),
\[
 \left(\frac{\lambda_n(M)}{L}\right)^{2n}
 \le G_T(n):=\sum_{s,t\in T}\sum_{k\ge n} L^{-k}(M^k)_{st}.
\]
Only finitely many entries occur, so entrywise transience makes \(G_T(n)\to0\).

Fix a section \(A=M_F\) of order \(n\). Zeroing its rows in \(T\) produces \(K\). Any nonzero eigenvalue of \(K\) would survive on \(M_{F\setminus T}\), contradicting the deleted radius. Cayley–Hamilton gives \(K^n=0\). For a complex eigenvalue of \(A\) of modulus \(r>0\), take \(y\) to be the componentwise modulus of its eigenvector. Let \(B=A/r,\ Q=K/r\) and let \(e\) be \(y\) restricted to \(T\) and extended by zero. From \(y\le By\) and \(y\le e+Qy\) one gets
\[
 y\le\sum_{k=n}^{2n-1}B^k e .
\]
In particular \(e\ne0\). Evaluating at a maximal coordinate of \(e\), dividing by its positive value and comparing finite and infinite powers gives \(1\le E G_T(n)\) whenever \(E\) dominates \((L/r)^k\) in this window. Taking \(E=(L/r)^{2n}\) proves the displayed power bound, first for each eigenvalue and then by closedness for both suprema. Zero eigenvalues satisfy it directly.

For any \(C>0\), once \(n\ge2C/L\), a modulus \(r>L-C/n\) would permit \(E=\exp(4C/L)\). The vanishing tail excludes this for all sufficiently large \(n\), uniformly over the sections. Thus \(\lambda_n(M)\le L-C/n\) eventually. This proves the full limit without requiring a maximizing section.

## Formal statement and scope

- [Definitions, lines 20–63](Solution_Full.lean#L20) use complex characteristic roots, all finite index subsets and ordinary multiplication of infinite matrices with nonnegative extended sums. The finiteness of the Green series is checked before using its real entries as majorants.
- [The reciprocal equivalence](Solution_Full.lean#L68) shows that the positivity in transience expresses the existence of the real reciprocal required by the source. Its standing convention is \(L<\infty\). Evaluating the normalized series at \(L=0\) by totalizing division would change the definition.
- [The deletion equivalence](Solution_Full.lean#L92) identifies the least-upper-bound formulation with zero intrinsic radius on the complement under the same finiteness convention.
- [The power bound](Solution_Full.lean#L466) is a public result for the order-\(n\) supremum. [The final theorem](Solution_Full.lean#L538) is `Savchenko.transient_gap`, with hypotheses of nonnegativity, transience and almost quasi-nilpotence on an infinite index type. The two proofs share the uniform estimate and use different final steps.

## Verification and evidence

Run `./verify.sh` from this directory. The [release verifier](verify.sh) uses the pinned Lean environment, checks [all four dependency lists](verification/lean.log), repeats [the integer walk tests](walk_test.py) and rebuilds [the self-contained source](paper/main.tex).

All four public results list only `propext`, `Classical.choice` and `Quot.sound`. The exact walk tests cover 530 weighted sections and 1,631 valid deletion pairs, 1,206 reducible. [Tectonic's log](verification/tectonic.log) and the regenerated TeX log have no warnings. I inspected the three rendered pages and confirmed that the final build's render agrees pixel for pixel.

[Search record](PRIORITY.md) · [Search summary](verification/priority-summary.log) · [Work log](WORKLOG.md) · [Checksums](verification/SHA256SUMS)

I found no prior resolution of this statement. [Reference 19](https://arxiv.org/pdf/2311.13340v1#page=9) gives a positive lower bound. The known Conjecture 1 proofs concern weighted summability. Some citation and supplementary search requests were rate-limited, and GitHub truncated an additional proofs directory listing. The search record describes the completed subject trees and omissions. Priority is unconfirmed. See the [independent report](AUDIT_ENDSTATE.md) for the subsequent review.
