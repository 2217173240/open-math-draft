# ENDSTATE_COMPLETE_LEAN — Boolean witness families

**Scope.** [Couch, Kalinowski, Leck, Mammoliti, Montgomery and Roberts, arXiv:2612.41817v1](https://arxiv.org/abs/2612.41817v1), Question 6.2 and, as a corollary, Question 6.1. This concerns the Boolean lattice in every dimension, including the empty ground set and all sizes from zero to the full cube.

[Read the four-page proof](paper/witnesses.pdf) · [TeX source](paper/witnesses.tex) · [Lean source](Solution_Full.lean) · [Verification logs](verification/) · [Work log](WORKLOG.md)

## Classification

Write \(N=2^n\). Use two ideals \(D,V\), where \(V\) is the complement of the upper envelope. The only table needed is
\[
 f_0(a,b)=\min(a,b),\qquad
 f_{r+1}(a,b)= f_r(\min(a,2^r),\lceil b/2\rceil)
     + f_r(\max(a-2^r,0),\lfloor b/2\rfloor).
\]
Among \(0\le a,b\le N\) with \(a-f_n(a,b)\ge m\), retain all pairs minimizing \(N-b+f_n(a,b)\). Call the minimum \(P\).

At a retained size pair recursively split each size into two nonincreasing section sizes. Keep precisely the splits whose two child table values add to the parent value. At dimension zero use the unique sets of the specified sizes in the singleton cube. Stack any two generated children for which each bit-one section is a subset of the corresponding bit-zero section. Output **every** \(m\)-element subfamily of \(D\setminus V\). All those selections have comparable closure exactly \(D\cup V^c\).

The table and root search use \(O(N^2)\) entries or scalar comparisons. Each split is tested on four integers, and every tight split has at least one compatible realization. For recognition one need only apply the tests to the two actual closure families \(D=\downarrow F,\ V=(\uparrow F)^c\). Output enumeration can repeat families. There is no claim of a unique parametrization or a short list of isomorphism types.

For Question 6.1 the criterion is \(m>0\) and \((P+m)^2-4Nm\) a nonnegative square. On any partition into blocks of sizes \(i,j\), all products of nonempty ideal and upper factors of sizes \(\alpha,\beta\) satisfying \(\alpha\beta=m\) and \(\alpha2^j+2^i\beta=P+m\) are witnesses, and these give all product witnesses. The main rule still gives every nonproduct witness.

## Formal coverage

All theorem names below are in the namespace `BooleanWitness`. A point is a Boolean characteristic function on Fin n, ordered pointwise. A family is a finite set of points. The predicates for the two closures and the original minimum are at lines 440–450. Products use an arbitrary bijection from the disjoint union of two coordinate blocks to Fin n.

| Lean results | Content |
| --- | --- |
| `split_bound` | Unconditional local inequality by induction on the dimension, transposed regrouping and a single exceptional split |
| `nested_attainment`, `ideal_bound` | Explicit nested sharp constructions and the matching bound for all pairs of ideals |
| `tree_iff`, `tight_split_realizable` | Both directions of the equality recursion and realizability of every tight numerical split |
| `witness_structure`, `classification`, `recognition`, `exact_envelope` | Both directions of Question 6.2, recognition on the given closures and exact closure of every output |
| `exists_best`, `root_output`, `exists_generated` | A scalar optimum, an attaining family and an output at every valid size |
| `product_counts`, `product_witness_iff`, `product_criterion`, `product_sizes` | Closure counts, all product witnesses, the square criterion, and its unconditional version with only scalar variables on the right |

The main equivalence is [classification](Solution_Full.lean#L550) and the unconditional product test is [product_sizes](Solution_Full.lean#L848). The arithmetic table has no optimization over families. The Lean proof does not import a specialized extremal combinatorics result. The paper's small example and running-time comments are explanatory and are not dependencies of either main theorem.

## Reproduction and status

- `./verify.sh` ran successfully. The public verifier uses the pinned Lake project and checks the complete source with `lake env lean`. Lean 4.33.1 emitted no errors or warnings. All 16 public theorems have dependency reports containing only propext, Classical.choice and Quot.sound. See [the raw Lean log](verification/lean.log).
- [The finite check](check_small.py) independently evaluates the original minimum on all families through dimension four, checks every pair of ideals against the generated sets, checks the exact closure of every selection, and tests product existence against all coordinate partitions. It found all 224 witnesses and eight product witnesses at \((4,7)\). At \((6,8)\) the scalar check gives \(P=38\) and discriminant 68. See [the output](small.log).
- The release verifier also compiled the standalone manuscript with Tectonic 0.17.0. The engine log and [driver log](verification/tectonic.log) have no warnings, missing characters, or bad boxes. I rendered and inspected all four pages.
- The checks above are the solver's own. See the [separate referee report](AUDIT_ENDSTATE.md) for independent tests.

## Prior work and limitations

The starting point was the supplied Wave 9a proposal. I used complementary ideal sizes and proved the key Boolean inequality directly. [Daykin, Kleitman and West, Theorem 4](https://www.dwest.web.illinois.edu/pubs/meets.pdf) gives simultaneous extremizers. [Gowty, Horsley and Mammoliti](https://arxiv.org/abs/2212.13112v2) give the profile, nested witnesses and some equality cases. Couch et al. already supply the scalar reduction and product factor construction. The classification retains all tight section choices and all allowable selections, even on plateaus.

I found no public classification resolving 6.2 in the checked sources. Both pertinent Blake Stone papers in Discrete-Mathematics and [trureturing issue 48228](https://github.com/the-omega-institute/trureturing/issues/48228) concern Question 6.5. I inspected the actual Combinatorics subtree as well. See [the search record](WORKLOG.md). Semantic Scholar returned HTTP 429 and OpenAlex returned HTTP 404, so the negative search does not establish priority.
