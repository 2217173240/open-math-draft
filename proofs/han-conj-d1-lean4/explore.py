"""Reproduce the exploratory basis comparison and moment subsequences.

The trial continuants here use subtraction of the previous term, so their
products obey the usual sum formula for Chebyshev polynomials. The proof and
check.py instead use addition. Both choices agree modulo 2.
"""


def data(n, c=None):
    """Compute g modulo 64, then a shifted difference and b modulo 16.

    The auxiliary list a has one extra initial term before the paper's a_0.
    Thus the paper's a_i equals a[i+1] here, and b_i equals b[i].
    """
    if c is None:
        c = [1, 0, -3, 4]
    g = [1]
    for i in range(1, 2*n+8):
        ks = range(i % 2, min(len(c), i+1), 2)
        g.append(sum(c[k]*g[(i-k)//2] for k in ks) % 64)
    a = [(g[i+2]-g[i])//4 % 16 for i in range(len(g)-2)]
    assert all((g[i+2]-g[i]) % 4 == 0 for i in range(len(a)))
    b = [(a[i+3]-a[i+1]) % 16 for i in range(len(a)-3)]
    return g, a, b


def polys(n, eps=1):
    """U_j with argument t^4 + eps*t^2, leading coefficient 1."""
    u, v = {}, {0: 1}
    for _ in range(n):
        yield v
        w = {}
        for i, a in v.items():
            w[i+4] = (w.get(i+4, 0)+a) % 16
            w[i+2] = (w.get(i+2, 0)+eps*a) % 16
        for i, a in u.items():
            w[i] = (w.get(i, 0)-a) % 16
        u, v = v, w


def get(x, q, s=0):
    return sum(x[k+s]*v for k, v in q.items()) % 16


def expand(x, Q):
    return [[get(x, q, s) for s in range(8)] for q in Q]


def dot(X, i, j, s=0):
    return sum(X[k][s] for k in range(abs(i-j), i+j+1, 2)) % 16


def gram(n, eps=1):
    _, a, b = data(4*n+4)
    Q = list(polys(2*n, eps))
    B, A = expand(b, Q), expand(a, Q)

    def ent(i, j):
        k, r = divmod(i, 4)
        l, s = divmod(j, 4)
        corr = 4*(A[k][r+1]*A[l][s+2]+A[k][r+2]*A[l][s+1])
        return (dot(B, k, l, r+s)-corr) % 16

    return [[ent(i, j) for j in range(4*n)] for i in range(4*n)], A, B


def schur(M, k):
    """Eliminate the leading k by k block using unit pivots over Z/16."""
    M = [row[:] for row in M]
    for i in range(k):
        t = next(t for t in range(i, k) if M[t][i] % 2)
        M[i], M[t] = M[t], M[i]
        row = M[i]
        inv = pow(row[i], -1, 16)
        for j in range(i+1, len(M)):
            c = M[j][i]*inv % 16
            if c:
                M[j] = [(a-c*b) % 16 for a, b in zip(M[j], row)]
    return [row[k:] for row in M[k:]]


def transform(x, count=68):
    """Successive moments on powers of y^2-y, reduced modulo four."""
    out = []
    for _ in range(count):
        out.append(str(x[0] % 4))
        x = [(a-b) % 4 for a, b in zip(x[2:], x[1:])]
    return "".join(out)


def main():
    for eps in (1, -1):
        n = 22
        M, A, B = gram(n, eps)
        print("eps", eps, "| j, raw diagonal, pivot diagonal, pivot row 0, raw moments, boundary")
        for j in range(n):
            P = schur([row[:4*j+4] for row in M[:4*j+4]], 4*j)
            print("%2d" % j, [M[k][k] for k in range(4*j, 4*j+4)],
                  [P[k][k] for k in range(4)], P[0],
                  [dot(B, j, j, s) for s in range(5)], A[j][1:5])
        for k in range(7):
            print(k, "".join(format(row[k], "x") for row in B))
    _, a, b = data(1000)
    ell = [0] + a
    for name, values in [("A", ell), ("B", ell[1:]), ("m", b[::2]),
                         ("d", b[1::2]), ("yd", b[3::2])]:
        print(name, transform(values))


if __name__ == "__main__":
    main()
