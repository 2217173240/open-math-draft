"""Integer and basis-vector sanity checks. The proof is in Solution_Full.lean."""
from itertools import product


def matrix_product(A, B):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in A]


def transpose(A):
    return list(map(list, zip(*A)))


def main():
    # Nonsymmetric rank-five coefficient and a permutation with noncentral square.
    B = [[int(i < 5 and i + 1 == j) for j in range(7)] for i in range(7)]
    Y = [[int((i + 1) % 7 == j) for j in range(7)] for i in range(7)]
    Y2 = matrix_product(Y, Y)
    assert transpose(matrix_product(B, Y2)) == matrix_product(transpose(Y2), transpose(B))
    assert transpose(matrix_product(B, Y2)) != matrix_product(transpose(B), transpose(Y2))
    counts = dict(positive=0, negative=0, boundary=0, hard=0, shifts=0)
    for n in range(7, 101):
        for k in range(2, n - 1):
            d, p = n - k, n - 2
            assert (p <= 3 * d) == (3 * k <= 2 * n + 2)
            if p > 3 * d:
                counts["negative"] += 1
                assert p >= 2 * d + (d + 1) and 2 * d >= d + 1
                continue
            counts["positive"] += 1
            counts["boundary"] += p == 3 * d
            # Feasible w with t>d must have w>=d+1 and p-w+1>=d+1.
            for w in range(d + 1, p - d + 1):
                u, h = (w + 1) // 2, w // 2
                assert max(u, h) <= d and w <= k - 2
                assert w - d - 1 < min(u, h)
                assert (u - 2) + u <= w - 1
                counts["hard"] += 1
    # The first s vectors are lifts, followed by m kernel vectors.
    for k, m in product(range(2, 21), range(2, 25)):
        if m < k:
            continue
        for s in range(k + 1):
            for i in range(m + s):
                j = i
                for _ in range(k):
                    j = j + 1 if j is not None and j + 1 < s + k else None
                assert j == (i + k if i < s else None)
            counts["shifts"] += 1
    print("Exact transpose order check passed, reversed order rejected")
    print(counts)


if __name__ == "__main__":
    main()
