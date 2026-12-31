"""Reproduce the quartic moment and binary continuant experiments."""
import sys


def moments():
    a = [1, 3]
    for n in range(2, 1001):
        rhs = a[(n-3)//2] if n % 2 else 0
        a.append((a[-1]-a[-2]+rhs) % 4)
    print("first 24 moments mod 4", a[:24])
    table = []
    for r in range(12):
        v, row = a[r:], []
        for _ in range(44):
            row.append(v[0])
            v = [(v[i+4]-v[i+3]+v[i+2]) % 4 for i in range(len(v)-4)]
        table.append(row)
        print("%2d" % r, "".join(str(x % 2) for x in row), "".join(map(str, row)))
    for k in range(43):
        assert all(table[r][k] % 2 == 0 for r in [2, 3, 4])
        assert table[5][k] % 2 == table[6][k] % 2 == table[8][k] % 2
        assert table[4][k] == (2*table[1][k+1]) % 4


def continuants():
    # Bit i denotes the coefficient of T^i in F_2[T].
    d = [1, 2]
    for _ in range(15):
        d.append((d[-1] << 1) ^ d[-2])

    def pairing(u, v, offset):
        return sum(1 for i in range(20) if (u >> i) & 1
                   for j in range(20) if (v >> j) & 1
                   and (i+j+offset) & (i+j+offset+1) == 0) % 2

    print("continuant pairings, shifts 0 and 1")
    for i, a in enumerate(d[:9]):
        m = [pairing(a, b, 0) for b in d[:9]]
        n = [pairing(a, b, 1) for b in d[:9]]
        assert n == [int(j == i) for j in range(9)]
        print(m, n)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run Python with assertions enabled.")
    moments()
    continuants()
