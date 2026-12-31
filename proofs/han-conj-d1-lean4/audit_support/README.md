# Independent numerical checks

Compare independent exact determinants and modular tests on signed lifts and boundary cases. The referee wrote this program separately from the experiments used to develop the proof. The [recorded output](independent.txt) was reproduced in the release directory. The formal theorem does not rely on these tests.

Run from the repository root with Python 3 and assertions enabled.

```sh
unset PYTHONOPTIMIZE
python3 -B audit_support/independent.py
```

The [referee report](../AUDIT_ENDSTATE.md) describes the scope of the review. The working directory for the review also contained temporary compilation copies, page images and network responses. This release includes the standalone numerical check and its output. The solver’s verifier and [verification logs](../verification/) reproduce the main proof and paper.
