"""Certify the shifted-basis Jack conjecture in finite degrees, for ALL y > 0.

Only integer arithmetic and fractions. For the interpolation bounds and the
determinant of the shifted basis, see paper/proof_goe_integrality.tex.
Run without arguments for n=1,...,7. Supply integers to check other degrees.
"""
from collections import Counter
from fractions import Fraction
from math import factorial, gcd, lcm, prod
from sys import argv


def partitions(n, bound):
    if not n:
        yield ()
    for k in range(1, min(n, bound)+1):
        for tail in partitions(n-k, k):
            yield (k,) + tail


def below(mu, lam):
    return all(sum(mu[:k]) <= sum(lam[:k]) for k in range(1, len(mu)+1))


def z(rho):
    return prod(i**m * factorial(m) for i, m in Counter(rho).items())


def power_to_monomial(rho):
    # In p_k m_nu, the multiplicity of the resulting part t+k in the
    # target equals the number of choices of the variable hit by p_k.
    expansion = {(): 1}
    for k in rho:
        out = Counter()
        for nu, a in expansion.items():
            for t in {0, *nu}:
                parts = list(nu)
                if t:
                    parts.remove(t)
                parts.append(t+k)
                out[tuple(sorted(parts, reverse=True))] += a * parts.count(t+k)
        expansion = out
    return expansion


def monomials(P):
    # Invert the upper triangular transition, clearing row denominators.
    d = len(P)
    rows = [None]*d
    for i in reversed(range(d)):
        row = P[i]
        assert row[i] and not any(row[:i])
        rows[i] = [(int(j == i) - sum(row[k]*rows[k][j] for k in range(i+1, d)))
                   * Fraction(1, row[i]) for j in range(d)]
    return [[int(t * L) for t in row] for row in rows
            for L in [lcm(*(t.denominator for t in row))]]


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def exact(a, b):
    q, r = divmod(a, b)
    assert not r, (a, b)
    return q


def jack_sample(mons, weights):
    # Gram-Schmidt from the least dominant partition. Each vector is
    # normalized by [p_(1^n)] = 1, i.e. [m_(1^n)] = n!.
    rows, weighted, norms = [], [], []
    for v in mons:
        for w, dual, norm in zip(rows, weighted, norms):
            c = dot(v, dual)
            if c:
                v = [norm*a-c*b for a, b in zip(v, w)]
                g = gcd(*v)
                v = [a//g for a in v]
        v = [exact(a, v[0]) for a in v]
        rows.append(v)
        weighted.append([a*b for a, b in zip(v, weights)])
        norms.append(dot(v, weighted[-1]))
    return rows


def interpolate(samples):
    # Newton differences at 1,...,d+1. Integer coefficients imply that
    # the i-th forward difference is divisible by i!.
    samples = list(samples)
    out, basis = [0]*len(samples), [1]
    for i in range(len(out)):
        c = exact(samples[0], factorial(i))
        for j, a in enumerate(basis):
            out[j] += a*c
        basis = [a-(i+1)*b for a, b in zip([0]+basis, basis+[0])]
        samples = [b-a for a, b in zip(samples, samples[1:])]
    return out


def evaluate(poly, x):
    val = 0
    for a in reversed(poly):
        val = val*x + a
    return val


def certify(n):
    parts = list(partitions(n, n))
    d = len(parts)
    P = [[e[mu] for mu in parts] for rho in parts for e in [power_to_monomial(rho)]]
    mons = monomials(P)
    def weights(x):
        return [z(rho)*x**len(rho) for rho in parts]

    samples = [jack_sample(mons, weights(x)) for x in range(1, n+1)]
    jack = [[interpolate(row[i][r] for row in samples) for r in range(d)] for i in range(d)]
    allowed = [[below(mu, lam) for mu in parts] for lam in parts]
    for i in range(d):
        assert jack[i][0] == [1]+[0]*(n-1)
        for r, rho in enumerate(parts):
            assert not any(jack[i][r][n-len(rho)+1:])
        # Triangularity as polynomials in x, including incomparable pairs.
        for j in range(d):
            if not allowed[i][j]:
                assert all(sum(jack[i][r][k]*P[r][j] for r in range(d)) == 0
                           for k in range(n))

    def jack_at(x):
        return [[evaluate(poly, x) for poly in row] for row in jack]

    # Each scalar product has degree <= 2n-1. Check all off-diagonal
    # identities at 2n points. The three defining properties now hold
    # identically, independent of how the candidate polynomials arose.
    for x in range(1, 2*n+1):
        A = jack_at(x)
        for i, u in enumerate(A):
            dual = [a*b for a, b in zip(u, weights(x))]
            assert all(dot(v, dual) == 0 for v in A[:i])

    N = n*(n-1)//2
    data = {(i, j, t): [] for i in range(d) for j in range(d) for t in range(n)
            if allowed[i][j]}
    # The other pairs are zero by triangularity and closure of dominance.
    for y in range(1, N+n+2):
        D = prod(i+k*y for i in range(1, n) for k in range(1, n+1-i))
        dual = [[a*b for a, b in zip(row, weights(y))] for row in jack_at(y)]
        # Evaluate each shifted basis polynomial at x=y/i and multiply by i^(n-1).
        T = [[prod(i+k*y for k in range(1, n-t))*prod((i-l)*y for l in range(1, t+1))
              for t in range(i)] for i in range(1, n+1)]
        V = [[y**k * i**(n-1-k) for k in range(n)] for i in range(1, n+1)]
        for i, row in enumerate(jack):
            # Cramer's rule gives integer coefficients after scaling by D.
            X = []
            for t in range(n):
                X.append([exact(D*dot(poly, V[t])-sum(T[t][k]*X[k][r] for k in range(t)),
                                T[t][t]) for r, poly in enumerate(row)])
                for j, ok in enumerate(allowed[i]):
                    if ok:
                        data[i, j, t].append(dot(X[t], dual[j]))
    nonzero = 0
    for (i, j, t), values in data.items():
        # D * norm_mu * c_{lambda,mu}(t) has degree <= N+n-t.
        num = interpolate(values)
        assert not any(num[N+n-t+1:])
        if any(num):
            nonzero += 1
            if min(num) < 0:
                raise ValueError(("mixed numerator, sign needs separate analysis",
                                  n, parts[i], parts[j], t, num))
    print(f"n={n}: {d} partitions, {d*d*n} coefficients, {nonzero} nonzero, "
          "all nonnegative for every y>0", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the certificate with Python assertions enabled")
    for degree in list(map(int, argv[1:])) or range(1, 8):
        certify(degree)
