"""Exact zero check in Z[X]/Phi_(2n) and an independent quotient derivative check."""
from cmath import exp
from math import cos, isclose, pi, sin

CASES = [(24, 4, 7), (24, 6, 5), (30, 3, 11), (30, 10, 4), (40, 8, 11), (40, 10, 9)]
PHI = {
    48: {16: 1, 8: -1, 0: 1},
    60: {16: 1, 14: 1, 10: -1, 8: -1, 6: -1, 2: 1, 0: 1},
    80: {32: 1, 24: -1, 16: 1, 8: -1, 0: 1},
}


def product(order, factors):
    """Use X^a + X^(-a) for twice cosine, X^a - X^(-a) for 2i times sine."""
    poly = [1] + [0] * (order - 1)
    for a, sign in factors:
        poly = [poly[(i - a) % order] + sign * poly[(i + a) % order] for i in range(order)]
    phi = PHI[order]
    degree = max(phi)
    for i in range(order - 1, degree - 1, -1):
        coeff = poly[i]
        for j, multiplier in phi.items():
            poly[i - degree + j] -= coeff * multiplier
    return poly[:degree]


def check(n, m, j):
    p = m + 1
    # Exactly cos(x) sin(beta) sin(u) cos(v) = sin(x) cos(beta) cos(u) sin(v).
    assert product(2*n, [(1, 1), (p, -1), (j, -1), (p*j, 1)]) == product(
        2*n, [(1, -1), (p, 1), (j, 1), (p*j, -1)])
    x = pi / n
    mu = exp(-2j * x)
    b = p * x
    s, S = sin(x)**2, sin(b)**2
    tau = sin(m*x) / (2*cos(x)*sin(b))
    R = (S-s)**2 / (S*(1-S))
    # Exact derivative formula from the t=0 specialization in the paper.
    predicted = -16*S*s*(1-s)/(n*cos(b)*R)
    total = 0.
    for h in (j, n-j):
        k = h + 1
        z = mu**(p*k)
        delta = z - mu**p
        den = sum(mu**(r*k) - mu**r for r in range(p)) + tau*delta
        num = 2/n*sin(b)*(1-z)
        assert abs((num/den).imag) < 1e-12
        total += (-num*delta/den**2).imag
    assert isclose(predicted, total, rel_tol=1e-10) and total < 0
    print(f"({n:2}, {m:2}, {j:2})   exact t = 0    pair derivative {total:.14f}")


if __name__ == "__main__":
    for case in CASES:
        check(*case)
