# Independent numerical checks

Check the shift and index conventions, signed coefficient lifts and the representative entries in the author’s table. The referee wrote this program separately from the experiments used to develop the proof. The [recorded output](exact_check.log) was reproduced in the release directory. The formal theorem does not rely on these tests.

Run from the repository root with Python 3 and assertions enabled.

```sh
unset PYTHONOPTIMIZE
mkdir -p audit_support/priority
curl -fsSL 'https://raw.githubusercontent.com/GuoniuHan/mahlerhankel/6029029c000933f10a6c16752549b6304736d0b7/opencasesb2.txt' -o audit_support/priority/opencasesb2.txt
echo '908f582d00e6d3db283b34d8bdaa9d542a2f894b81105850d0ed1c8c84d180e4  audit_support/priority/opencasesb2.txt' | shasum -a 256 -c -
python3 -B audit_support/exact_check.py
```

The [referee report](../AUDIT_ENDSTATE.md) describes the scope of the review. The working directory for the review also contained temporary compilation copies, page images and network responses. This release includes the standalone numerical check and its output. The solver’s verifier and [verification logs](../verification/) reproduce the main proof and paper.
