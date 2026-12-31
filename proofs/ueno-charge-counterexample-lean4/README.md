# A counterexample to Ueno’s CHARGE conjecture

[Four-page proof](paper/charge.pdf) · [Lean source](Solution_Full.lean) · [Independent review](AUDIT_ENDSTATE.md)

[Ueno’s CHARGE conjecture](https://arxiv.org/pdf/2612.46238v1#page=53) asks whether every nonpersistent Kempe class of a pentagonal near-triangulation satisfies $F_2+4F_4\ge 2F_0$. The [68-vertex example](Solution_Full.lean#L378) violates it. The entire class contains 768 labelled colourings, of which 192 are non-full. Among the full colourings, 384 have zero exits, 192 have two, and none have four. Thus the two sides are **192 and 768**.

The [formal proof](Solution_Full.lean#L852) checks the triangle attachments, all exchanges and the complete reachable class directly. The [paper](paper/charge.pdf) also gives a general two-vertex extension argument and a self-contained finite certificate. The extension argument is separate from the Lean proof. The example has full fraction 3/4 and leaves the separate gap bound undecided.

The starting disk comes from Michael Amor Righi’s [67-vertex triangulation](https://doi.org/10.5281/zenodo.25365237) after deleting its distinguished vertex. The [original data](prior/witness67.txt) are included with [Righi’s MIT license](prior/Righi-LICENSE). Two new vertices change the boundary and make the resulting class nonpersistent.

Ueno’s boundary covering explains the symmetry of repeated colours. [Righi’s Proposition 5.2 and Lemma F.5](https://doi.org/10.5281/zenodo.25365237) use restriction and lifting for a related construction. Here two successive attachments each use three neighbours and replace a boundary vertex. The [independent replay](audit_support/independent.py) checks the drawing with rational coordinates and reconstructs all labelled moves. Run `(cd audit_support && python3 -B independent.py)` to regenerate the [coordinates](audit_support/coordinates.tsv) and [move table](audit_support/states.tsv).

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer, Tectonic 0.17.0 and `shasum`. From this directory run

```sh
./verify.sh
```

The first run may download the pinned Lean toolchain, Mathlib and TeX resources. Set `FORMAL_CONJECTURES` to an absolute path to reuse an existing Lake environment with the pinned Mathlib revision, or `TECTONIC` to select a compiler.

The [verifier](verify.sh) enumerates the class, checks both generated files, replays the [seven Lean declarations](verification/lean.log) and rebuilds [the paper](paper/charge.tex). To check the 32 printed orbit rows and all 6,720 directed labelled moves using only the TeX file and Python, run `python3 -B paper/check_certificate.py`. The optional C++ search program is independent of the formal result.

See the [work log](WORKLOG.md) and [delivery notes](ENDSTATE_DELIVERY.md) for provenance and scope. AI agents produced the proof, manuscript and independent review. We make no claim of priority.
