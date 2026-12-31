"""Exact tests using Taylor coefficients of the original differentiated columns."""
from fractions import Fraction as R
from math import factorial, prod
from itertools import combinations


def columns(s, z, d):
    # phi(s(z+h))/phi(sz) = exp(-s^2 z h) exp(-s^2 h^2/2).
    # Obtain each series coefficient by direct convolution, without a jet recurrence.
    a, b = -(s ** 2) * z, -(s ** 2) / R(2)
    coeff = [sum(a ** (r - 2*j) * b ** j / R(factorial(r - 2*j) * factorial(j))
                 for j in range(r//2 + 1)) for r in range(d+1)]
    value = [s * factorial(r-1) * coeff[r-1] for r in range(1, d+1)]
    tangent = [factorial(r) * (z * coeff[r] + coeff[r-1]) for r in range(1, d+1)]
    return value, tangent


def det(rows):
    a = list(map(list, rows))
    ans = R(1)
    for k in range(len(a)):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return R(0)
        if k != pivot:
            a[k], a[pivot] = a[pivot], a[k]
            ans = -ans
        ans *= a[k][k]
        for i in range(k+1, len(a)):
            c = a[i][k] / a[k][k]
            if c:
                for j in range(k+1, len(a)):
                    a[i][j] -= c * a[k][j]
    return ans


def original(s, z):
    pairs = [columns(t, z, 2*len(s)-1) for t in s]
    values, tangents = map(list, zip(*pairs))
    return det(zip(*(values + tangents[:-1])))


def formula(s, z):
    n = len(s)-1
    return ((-1)**(n//2) * 2**n * s[-1] * prod(t**3 for t in s[:-1])
            * prod((x**2-y**2)**4 for x, y in combinations(s[:-1], 2))
            * prod((x**2-s[-1]**2)**2 for x in s[:-1]) * z**((2*n+1)*n))


def main():
    checks = 0
    for k in range(1, 13):
        integers = list(range(1, k+1))
        scales = [integers]
        if 2 <= k <= 7:
            scales.append([R(2*i+1, i+1) for i in range(k)])
        if k in (2, 3, 5):
            scales.extend([[0] + integers[1:], [1]*k, integers[::-1],
                           [-1] + integers[1:]])
        for s in scales:
            for z in (-2, 0, 1, R(3, 5)):
                q = original(s, z)
                if q != formula(s, z):
                    raise ValueError((k, s, z, q, formula(s, z)))
                if s == integers and z == 0 and q != (1 if k == 1 else 0):
                    raise ValueError(("origin", k, q))
                if s == integers and z == 1:
                    if k == 12 and len(str(abs(q))) != 412:
                        raise ValueError(("digit count", k, q))
                    print(f"K={k:2d}  s=1..K  z=1  digits={len(str(abs(q))):3d}  Q={q}")
                checks += 1
    print(f"PASS  {checks} exact comparisons")


if __name__ == "__main__":
    main()
