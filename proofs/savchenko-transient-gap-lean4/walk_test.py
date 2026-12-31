"""Exact finite checks for the walk window, including all 3-vertex supports."""
from itertools import product
import json


def mat(n, f):
    return tuple(tuple(f(i, j) for j in range(n)) for i in range(n))


def mul(a, b):
    n = len(a)
    return mat(n, lambda i, j: sum(a[i][k]*b[k][j] for k in range(n)))


def powers(a, d):
    p = [mat(len(a), lambda i, j: int(i == j))]
    for _ in range(d):
        p.append(mul(p[-1], a))
    return p


def test():
    counts = dict(supports=0, valid_deletions=0, reducible=0, positive_radius=0,
                  strict_overcounts=0, invalid_counterchecks=0, sections=0)
    for n in range(1, 4):
        for bits in product(range(2), repeat=n*n):
            counts["supports"] += 1
            a = mat(n, lambda i, j: bits[i*n+j]*(1+(2*i+3*j+2*i*j) % 7))
            p = powers(a, 2*n)
            reducible = any(not any(b[i][j] for b in p[:n])
                            for i in range(n) for j in range(n))
            # Each such a is a non-leading principal section of this larger matrix.
            full = mat(n+1, lambda i, j: a[i-1][j-1] if i*j else i+j+1)
            for k, b in enumerate(powers(full, 2*n)):
                assert all(p[k][i][j] <= b[i+1][j+1]
                           for i in range(n) for j in range(n))
            counts["sections"] += 1
            for mask in product(range(2), repeat=n):
                q = mat(n, lambda i, j: 0 if mask[i] else a[i][j])
                d = mat(n, lambda i, j: 0 if mask[j] else q[i][j])
                zero = mat(n, lambda *_: 0)
                valid = powers(d, n)[n] == zero
                assert valid == (powers(q, n)[n] == zero)
                # Count paths once for every time from n to 2n-1 they hit T.
                upper = mat(n, lambda i, j: sum(
                    p[k][i][t]*p[2*n-k][t][j] for t in range(n) if mask[t]
                    for k in range(n, 2*n)))
                gaps = [upper[i][j]-p[2*n][i][j] for i in range(n) for j in range(n)]
                if not valid:
                    counts["invalid_counterchecks"] += int(min(gaps) < 0)
                    continue
                assert min(gaps) >= 0
                counts["valid_deletions"] += 1
                counts["strict_overcounts"] += int(max(gaps) > 0)
                counts["reducible"] += int(reducible)
                counts["positive_radius"] += int(p[n] != zero)
    assert counts["reducible"] > 0 and counts["strict_overcounts"] > 0
    assert counts["invalid_counterchecks"] > 0
    print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    test()
