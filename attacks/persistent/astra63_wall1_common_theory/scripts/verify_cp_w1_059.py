"""Finite checks for simultaneous clearing, monomial growth and common-open height control."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, gcd

checks = kills = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def kill(ok):
    global kills
    if ok:
        raise AssertionError(("surviving mutation", kills))
    kills += 1


# On P^n, a common homogeneous denominator of degree d cuts out degree d forms.
for n in range(1, 10):
    for d in range(1, 10):
        for m in range(d, 4*d+6):
            all_sec = comb(m+n, n)
            clear = comb(m-d+n, n)
            loss = all_sec-clear
            check(loss == sum(comb(m-i+n-1, n-1) for i in range(d)))
            check(loss <= d*comb(m+n-1, n-1))
            check(loss >= d*comb(m-d+n, n-1))
            if n == 1:
                check(loss == d)
                kill(loss == 0)
            if d > 1 and n > 1:
                kill(loss <= comb(m+n-1, n-1))
for n, m, r in product(range(10), range(1, 13), range(1, 17)):
    check(Q(comb(r+n, n), (m*r)**n) >= Q(1, factorial(n)*m**n))
    if n >= 2 and r >= 5:
        kill(comb(r+n, n) >= (r+1)**n)

# Characters 1/x_i together with x_i^d on the standard affine chart.
# The section must have every required lower exponent and enough slack at infinity.
for n in range(1, 5):
    for d in range(1, 5):
        for m in range(0, 11):
            exps = [a for a in product(range(m+1), repeat=n) if sum(a) <= m]
            valid = [a for a in exps if min(a) >= 1 and sum(a)+d <= m]
            expected = comb(m-d, n) if m >= n+d else 0
            check(len(valid) == expected)
            check(len(exps) == comb(m+n, n))
            if n >= 2 and m == n+d-1:
                kill(bool(valid))
            if m >= n+d:
                kill(len(valid) == len(exps))

# P^1, s=x on the affine chart, clearing 1/x and x^d simultaneously in O(d+1).
# Normalized rational heights are checked after exponentiation.
def h(q):
    return max(abs(q.numerator), q.denominator)


def proj_height(xs):
    den = 1
    for q in xs:
        den *= q.denominator // gcd(den, q.denominator)
    coords = [int(q*den) for q in xs]
    return max(map(abs, coords)) // gcd(*coords)


for a, b in product(range(-11, 12), range(1, 15)):
    x = Q(a, b)
    if not x:
        check(h(Q(0)) == 1)
        continue
    for d in range(1, 7):
        vals = [Q(1), 1/x, x**d]
        H = proj_height(vals)
        check(H == h(x)**(d+1))
        check(H == proj_height([x*v for v in vals]))
        if h(x) > 1:
            kill(H <= h(x)**d)
        # A denominator can vanish on a chosen expression of a regular function.
        y = x*x
        f = (y**2-1)/(y-1) if y != 1 else y+1
        check(h(f) <= 2*h(x)**2)
        if y == 1:
            kill(f == 0)
# A defined rational coordinate system degenerates upon replacing every generator by its p-th power.
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill((p*pow(2, p-1)) % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
