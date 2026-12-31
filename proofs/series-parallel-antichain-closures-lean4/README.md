# Two closure sizes of antichains determine a series-parallel order

[Paper](paper/antichains.pdf) · [Formal theorem](Solution_Full.lean#L1062) · [Independent review](AUDIT_ENDSTATE.md)

For every antichain $A$ in a finite series-parallel order $P$, record the sizes of its inclusive downset and upset. Include the empty antichain.

$$
F_P(x,y)=\sum_{A\text{ antichain}} x^{|\downarrow A|} y^{|\uparrow A|}.
$$

The [projection theorem](Solution_Full.lean#L276) identifies this polynomial with the constant term in $w$ of $\Phi(P;1/w,1,x,y,w)$ in [George and Yeats, §3](https://arxiv.org/pdf/2610.23399v1#page=12). [Reconstruction](Solution_Full.lean#L995) shows that two such orders agree on this statistic exactly when they are isomorphic.

The argument uses the two boundary rows of the polynomial to separate component terms, then evaluates at a negative rational number to prevent cancellation between distinct components. The [exact tests](verification/test_bridge.py) include failures of a one-sided bound and a positive evaluation.

## Reproduction

Run `./verify.sh` from the repository root with Elan, Git, Python 3.10 or later, Tectonic 0.17.0 and `shasum` available. The first build may download Lean, Mathlib and TeX resources. Set `FORMAL_CONJECTURES` to use a matching prebuilt environment. Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` are pinned.

The script checks the [four public theorem reports](verification/lean.log), compares the [exact tests](verification/numerical.log) and rebuilds the four-page paper. See [the proof map](ENDSTATE_DELIVERY.md), [research log](WORKLOG.md) and [priority investigation](PRIORITY.md). AI agents produced the proof, paper and review. No priority claim is made.
