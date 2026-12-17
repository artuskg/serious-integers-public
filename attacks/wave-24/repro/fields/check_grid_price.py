"""Exact controls for the compulsory factors and the weighted cover (Python 3.10+)."""
from fractions import Fraction
from math import gcd


def direct(s):
    pairs = [(a, b) for a in range(1, s) for b in range(a + 1, s - a + 1)
             if gcd(a, b) == 1]
    even = [(a, b) for a in range(1, s) for b in range(2, s - a + 1, 2)]
    return (len(pairs), sum(a + b for a, b in pairs), sum(b for _, b in pairs),
            len(even), sum(a + b for a, b in even))


def by_diagonal(s):
    # On a+b=m use inclusion-exclusion on common divisors of b and m.
    mu = [0] * (s + 1)
    mu[1] = 1
    for d in range(1, s + 1):
        for multiple in range(2*d, s + 1, d):
            mu[multiple] -= mu[d]
    p = first = second = q = total = 0
    for m in range(3, s + 1):
        q += (m - 1) // 2
        total += m * ((m - 1) // 2)
        for d in range(1, m + 1):
            if m % d or not mu[d]:
                continue
            lo = m // (2*d)
            hi = (m - 1) // d
            p += mu[d] * (hi - lo)
            first += mu[d] * m * (hi - lo)
            second += mu[d] * d * (hi*(hi+1) - lo*(lo+1)) // 2
    return p, first, second, q, total


def check(j):
    t = j + 1
    n = 3*t
    s = 18*j*t - n + 1
    p, first, second, q, total = direct(s)
    assert by_diagonal(s) == (p, first, second, q, total)
    degree = (n - 1)*(2 + 4*first + 4*total)
    exponent = 4*(n - 1)*(second + total)
    cost = (n - 1)*(2 + 8*p + 16*q)
    kappa = (1 + Fraction(5, 12*j)) / t
    delta = Fraction(1, 3) - kappa
    # exp(7/10)>2 and exp(2)>6 by their positive Taylor terms.
    x = Fraction(7, 10)
    assert 1 + x + x*x/2 + x**3/6 > 2
    assert 1 + 2 + Fraction(2**2, 2) + Fraction(2**3, 6) > 6
    loss = 59*t + (6*t + Fraction(1, 3*j))*x + 2
    assert loss < 64*t and delta > 0
    print(j, s, p, first, second, q, total, degree, exponent, cost, kappa, delta, loss)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for limit in range(2, 24):
        assert direct(limit) == by_diagonal(limit)
    print("j s p S1 S2 q T degree minimum_exponent neighbours kappa delta loss_upper")
    check(4)
    check(3)
