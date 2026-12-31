# Independent checks of the rational-run counterexample

The first reviewer reconstructed the 34 counts using a first-return recurrence and computed determinants with Newton identities. The second review compares the source's greatest-boundary rule with the stack transitions. It also checks the constants in Lean and the listing in the paper.

From the repository root, run these checks with Python 3.9 or later in a fresh directory.

```sh
(
  set -eu
  root=$(pwd -P)
  scratch=$(mktemp -d)
  cd "$scratch"
  python3 -IB "$root/audit_support/excursions.py" >excursions.log
  cmp excursions.log "$root/audit_support/excursions.log"
  cmp regenerated.json "$root/audit_support/reference-counts.txt"
  python3 -IB "$root/audit_support/adversary.py" >adversary.log
  cmp adversary.log "$root/audit_support/adversary.log"
  printf 'Matched both transcripts and the reconstructed data in %s\n' "$scratch"
)
```

[The first script](excursions.py) writes `regenerated.json` in its working directory. [The second](adversary.py) reads that fresh file, then compares it with the original [reference data](reference-counts.txt). The two transcripts are [excursions.log](excursions.log) and [adversary.log](adversary.log).

The finite comparisons can detect changes in the order of grades, the period or the endpoint rule. The proof for arbitrary lengths is in [the Lean equivalence](../Solution_Full.lean#L1923).
