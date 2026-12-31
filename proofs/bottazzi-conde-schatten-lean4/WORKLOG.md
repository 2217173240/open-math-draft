# Work log

## Question and priority check, 2026-12-30 Singapore time

Read the primary TeX at lines 66–155, 256–306, 1359–1376 and 1478–1571. The matrices are complex, the absolute value is the positive square root of the right Gram matrix, and admissibility quantifies the triangle inequality over *all* inputs. The external exponent is 1 here. Compare the 14 December Eriksson paper, §6 Q1 (extracted text 1102–1109) and the 15 December follow-up, §7 Q1(ii) (TeX 847–851). Both explicitly leave the trace question in the subquadratic range. The follow-up also discusses rigidity at p=1 and p>2. The operator-norm disproof is a separate statement.

Used the nine-source priority protocol. The Wave 9b gates and notes are leads. Read the source files directly and ran fresh read-only searches with priority.py and supplement.py. The independent referee’s report records the subsequent checks. Search results and limitations are recorded in ENDSTATE_DELIVERY.md. No OEIS identifier occurs. The live arXiv abstract and API both show version 1. The author's follow-up TeX from GitHub matches the local copy. The matching analysis repository subtrees include an arithmetic sum-of-moduli eigenvalue problem and a block-matrix fourth-moment problem, with different hypotheses and different conclusions. No match for the requested trace assertion was apparent.

## Proof design

Use Mathlib CFC.abs, CFC.rpow at real exponents and the real part of the trace of CFC.abs for the trace norm. Keep the two applications of the modulus visible. Derive an eigenvector change-of-basis lemma directly from the Hermitian functional calculus. A non-normalized eigenbasis with rational entries makes all checks of the Gram matrices exact. This avoids needing a hand-written choice of ordered eigenvalues. Jensen's inequality at each coordinate comes from the squared moduli of rows of the spectral unitary. The final comparison can use algebra of cubes in place of differentiation.

For the proposed endpoints the first two eigenvectors of the right Gram block are (1,±4) and (∓4,1), with eigenvalues 16 and 1/16. The third eigenvalue is 1024². Their 3/4 powers are 8, 1/8 and 32768. Move the block to coordinates 1,3 for the left Gram matrix. The diagonal of their mean is (10/17, 16384+1025/272, 16384+1025/272). At the midpoint the whole mean is diagonal, with entries 1 and two copies of 16384+1/2. The difference in large entries is 889/272. For u≥v≥25 the inequality 75(u²−v²) ≤ 2(u³−v³) follows on factoring u−v and using 2(u²+uv+v²) ≥ 75(u+v). This controls the loss at both large entries. For the midpoint argument the scaling by 2 must itself be proved from the definitions.

## Exact proof and extension

The initial exact file checked without warnings. It proves endpoint_gap with 193/2550 and exact_violation with 3/20 for the sum. This covers the universal assertion from the matrix definitions. The calculation uses CFC.abs and positive CFC powers in Complex matrices, without a numerical eigensolver. The entries 63/68 in the arrow matrix correspond to 63/34 before the symmetric average. The input, Gram products, inverse basis identities, powered spectra, diagonal Jensen argument, homogeneous rescaling, and real inequalities are all part of the Lean derivation.

For the classification I replaced the proposed eigenvalue asymptotics by diagonal comparison. Use a = small p, d = large p and b = cross p, where

    a = (16^(p/2) + 16 (1/16)^(p/2))/17,
    d = (16*16^(p/2) + (1/16)^(p/2))/17,
    b = 2(16^(p/2) − (1/16)^(p/2))/17.

Here a<1 for 0<p<2 by strict concavity with weights 1/17 and 16/17. For 0<r=q/p<1 use the same pair with free L. Writing w=(L²)^(p/2)/2, the excess of 2(w+d/2)^r over 2w^r is at most d/w^(1−r) because r−1<0. Choose w with w^(1−r)>d/(1−a^r). This gives an actual violation for each such p,q. For r>1 move the signed entry to the other diagonal of the two-by-two block. The new average is arrow(d,±b,w+a/2). With δ=(1−a)/4 and t=a/2+δ<1/2, it is bounded above by diag(C,w+t,w+t), C=d+2b²/δ. The difference is the Gram matrix of the two rows (b,−δ,0), (b,0,−δ) divided by δ, with an appropriate sign of b. Convex Jensen in the eigenbasis of the smaller matrix bounds the trace of its r-th power by the sum of the r-th powers of this diagonal. The recovery 2((w+1/2)^r−(w+t)^r) is at least 2(1/2−t)w^(r−1). The operator norm case uses w=C and the same majorant. Padding uses a rectangular isometry J and rpow_intertwine, including the zero complement. Lean accepted the negative direction for all these finite q, the operator norm, and every n≥3. Realizing w by L=(2w)^(1/p) is proved as well.

There is no Schatten triangle inequality located by searching installed Mathlib. To establish sufficiency at q=p directly, use the Hermitian dilation with off-diagonal blocks X and X*. On Hermitian matrices the trace of |T|^p is the maximum of the sums of the absolute p-th powers of the diagonal entries in orthonormal bases, by scalar Jensen with equality in an eigenbasis. This gives convexity. The p-th moment of our functional equals half that trace. A convex unit ball and homogeneity yield subadditivity by first using arbitrary positive upper bounds and then shrinking their slack.

## Full classification and validation

The p>2 range was already treated by Eriksson. I also derived it using an asymmetric combination, so the final theorem for part (a) does not depend on that paper as an assumption. Here a>1 by strict convexity. Pick y>1 with 1<y^p<a. The mixture weighs the matrix with off-diagonal entries y by 1/y, with the remaining weight m=1−1/y on the matrix carrying the signed diagonal entry divided by m. Each retains the large entry L. Their averages are diagonal. The mixture is the original arrow family. For q<p use a lower diagonal bound with first entry a−ε>y^p and remaining entries reduced by 2b²/ε. A two-row Gram matrix proves the bound. Lean uses Mathlib's CFC.rpow_le_rpow for 0≤q/p≤1 at this step. The paper proves the weaker trace order inequality directly from scalar Jensen. For q>p the diagonal Jensen inequality is in the needed direction at the mixture. For infinity one diagonal entry suffices. The strict finite inequalities are exactly low_gap and high_gap with the shifts of the paper. No passage to a limiting matrix or numerical differentiation is needed.

The finite and infinite cases are combined in Q, a subset of WithTop ℝ. Q_eq_singleton, Q_interval and no_nondegenerate_Q_three state the set consequences. The public traceNorm_coe verifies that the real-valued trace norm agrees with the entire complex trace of the modulus. Compilation checked all 15 public theorems with the three permitted axioms.

### Experiments and revisions

- The original fourth-power identity is checked as a redundant exact rational test in exact_check.py. Using a rational eigenbasis in Lean also handles arbitrary exponents. The original scalar tangent-line argument at H was replaced by a factored difference of cubes.
- The initial matrix simplification reduced some products to row-vector notation too early. Expanding Matrix.mul_apply before simplifying entries kept the basis checks finite. An inferred matrix argument caused a heartbeat timeout during generalization. Supplying X explicitly fixed it at default limits.
- I considered diagonalizing the final arrow matrices at variable L. Its off-diagonal perturbation can instead be bounded by completing a square. This removes the square root of a discriminant and every asymptotic remainder from the formalization.
- A direct search for existing Schatten-norm infrastructure did not locate the required inequality. The Hermitian convexity and dilation proof resolved the positive direction. The normalized triangle argument uses strictly positive upper bounds to include zero inputs.
- The first owner-qualified search used an incorrectly quoted CLI qualifier. Repeated via --owner in supplement.py. The broad raw code searches in subjects.py supplement the global CLI searches. Review the live receipts before relying on any query count.
- Final test: ./verify.sh from this directory. The original verification serialized the read-only lake env lean invocation, audits the diagnostics and dependencies, checks exact rational values, and runs cached Tectonic with logs. Exit code 0. Checked the five final PDF pages rendered with pdftoppm and verified SHA-256 checksums. The PDF has no warnings, missing glyphs, or overfull/underfull boxes. The infwarerr package information line in main.log describes its message facilities and is not a diagnostic.

This account covers the solver’s verification. See the [independent review](AUDIT_ENDSTATE.md) for the referee’s checks.
