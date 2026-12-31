"""Derive the complete transition table for H(z^i T^(4n)) modulo eight.

A state is a row of 16 residues, in increasing order of i. Strings under
V0..V3 list V(z^i T^(4n+j)) mod 4 for j = 0,1,2,3 in that order.
"""
from math import comb

WIDTH = 16


def step(row, digit):
    def halve(i):
        k, low = divmod(i, 2)
        if low:
            return row[k+1] - row[k]
        return -2*row[k]

    return tuple(sum(comb(4*digit, t) * halve(i+8*digit+t)
                     for t in range(4*digit+1)) % 8 for i in range(WIDTH))


def states():
    h = [0, 1]
    for i in range(2, WIDTH):
        k, low = divmod(i, 2)
        h.append((h[k+1]-h[k] if low else -2*h[k]) % 8)
    rows = [tuple(h)]
    # Iteration includes every newly discovered row.
    for row in rows:
        for digit in (0, 1):
            child = step(row, digit)
            if child not in rows:
                rows.append(child)
    return rows


def moment(row, i, j):
    return sum(comb(j, t)*row[i+2*j+t] for t in range(j+1)) % 8


def v(row, i, j):
    value = (moment(row, i+3, j) - 2*moment(row, i+2, j) + moment(row, i+1, j)) % 8
    assert value % 2 == 0
    return value // 2


def main():
    rows = states()
    assert len(rows) == 9
    mark = [int(v(r, 1, 3) % 2) for r in rows]
    assert mark == [1, 1, 0, 1, 0, 0, 1, 0, 0]
    print("s H[0..15]         L R V0   V1   V2   V3   mark")
    for s, row in enumerate(rows):
        left, right = (rows.index(step(row, b)) for b in (0, 1))
        assert (left == 0) == (s == 0) and right != 0
        assert mark[left] == int(s == 0) and mark[right] == mark[s]
        for j in range(4):
            delta = int(s == j == 0)
            a = mark[s] if j == 3 else int(s == 0 and j < 2)
            assert v(row, 0, j) % 2 == delta
            assert v(row, 1, j) % 2 == v(row, 2, j) % 2 == (a+delta) % 2
            assert v(row, 3, j) == v(row, 2, j)
            if j % 2 == 0:
                assert v(row, 2, j) == 2*delta
        values = ["".join(str(v(row, i, j)) for j in range(4)) for i in range(4)]
        print(s, "".join(map(str, row)), left, right, *values, mark[s])
    print("All transitions and moment identities passed.")


if __name__ == "__main__":
    main()
