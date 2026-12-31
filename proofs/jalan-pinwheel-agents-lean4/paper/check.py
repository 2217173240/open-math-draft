"""Check the finite lemma directly from the paper source. Use Python 3 without -O."""
from base64 import b64decode
from fractions import Fraction as F
from pathlib import Path
import json
from zlib import decompress

if not __debug__:
    raise RuntimeError("Run without -O")
text = Path(__file__).with_name("ruler.tex").read_text()
data = "".join(s[2:] for s in text.splitlines() if s.startswith("%!"))
rows, trees = json.loads(decompress(b64decode(data)))
assert len(rows) == 910 and len(trees) == 17
for cap, word in rows:
    assert word and all(0 <= i < len(cap) for i in word)
    for i, p in enumerate(cap):
        t = [j for j, x in enumerate(word) if x == i]
        if t:
            u = t[1:] + [len(word) + t[0]]
            assert all(b-a >= p for a, b in zip(t, u))

def score(lo):
    return (sum(F(1, p if p <= 9 else p-1) for p in lo)
            + F(1, max(9, max(lo)-1)))

def check(it, lo, hi):
    x = next(it)
    if x == 0:
        assert score(lo) < F(30221, 24480)
        return 1, 0
    if x > 0:
        cap = rows[x-1][0]
        assert len(cap) <= len(hi)
        assert all(h <= c for h, c in zip(hi, cap))
        return 0, 1
    i, m = divmod(-x, 32)
    assert i < len(lo)
    a, b = check(it, lo, [min(h, m) for h in hi[:i+1]] + hi[i+1:])
    c, d = check(it, lo[:i] + [max(l, m+1) for l in lo[i:]], hi)
    return a+c, b+d

print("arity   score leaves   calendar leaves")
totals = []
for n, tree in enumerate(trees, 1):
    it = iter(tree)
    a, b = check(it, [3]*n, [18]*n)
    assert next(it, None) is None
    print(f"{n:5d}{a:15d}{b:18d}")
    totals.append((a, b))
print("total", *(sum(col) for col in zip(*totals)))
print("All calendars and partitions verified.")
