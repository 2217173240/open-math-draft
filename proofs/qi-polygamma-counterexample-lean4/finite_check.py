"""Independent rational estimates for the supplied m=11 example (see WORKLOG.md).
This calculation is separate from the Lean proof for m=0.
"""
from fractions import Fraction as Q


def tail(first, exponent):
    return Q(1, first**exponent) + Q(1, (exponent-1) * first**(exponent-1))


def check():
    a, p, N = 10**32, 24, 10**300
    k, m = a-p, 11
    assert p == 2*m + 2 and k > 0 and k + p == a
    assert 8*Q(22, 7) < 26 and Q(4, 5)**2 < Q(3, 4)
    assert 1 + tail(2, 23) < 2 and Q(a, a-1) < 2
    assert Q(a+1, a) < 2 and a == (10**16)**2
    delta = Q(26**2//2 + 27, 10**16)
    local = tail(2, 23) + delta
    assert local*26 < 1
    # Keep the first-mode mass bound rather than replacing zeta(24) by 2.
    third = Q(8, 3) * Q(4, 5) / (3**24 * (1 + tail(2, 24)))
    rest = delta + tail(4, 23) + 26 * local**2 / (1 - 26*local)
    assert N == (10**150)**2 and N > 2*260
    assert 3**260 < 10**130
    smear = Q(26*(1 + 6*10**130), 10**150)
    assert third > Q(755, 10**14)
    assert rest < Q(50, 10**14)
    assert smear < Q(2, 10**18)
    assert third-rest-smear > Q(7, 10**12)
    print("Third mode > 755/10^14")
    print("Other density errors < 50/10^14")
    print("Gamma averaging error < 2/10^18")
    print("Negative expectation margin > 7/10^12")


if __name__ == "__main__":
    check()
