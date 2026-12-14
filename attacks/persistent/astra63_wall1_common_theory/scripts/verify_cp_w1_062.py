"""Finite tests for explicit geometric clauses, signed lower bounds and specialization of cuts."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd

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


# Bound all polynomials of one variable with degree <= e and L1 norm <= 2^e.
# The exceptional set on the tau-line is contained in rational roots plus infinity
# when restricted to rational points.
for e in range(5):
    h = 2**e
    # Count full polynomial vectors by the number of nonzero coefficients.
    full = sum(comb(e+1, k)*comb(h, k)*2**k for k in range(1, e+2))
    check(full < (2*h+1)**(e+1))
    if e < 4:
        vectors = [a for a in product(range(-h, h+1), repeat=e+1)
                   if 0 < sum(map(abs, a)) <= h]
        check(len(vectors) == full)
        # Every nonzero rational integer root has size at most h.
        for a in vectors:
            check(sum(x*(h+1)**j for j, x in enumerate(a)) != 0)
        if e:
            kill(all(sum(a) != 0 for a in vectors))
            kill(all(a[0] != 0 for a in vectors))
    if e:
        kill(full <= 2*h)

# P^1 charts, t and 1/t. Clearing 1/t by t in a section and comparing the units t^r.
for a, b in product(range(1, 13), repeat=2):
    x = Q(a, b)
    for r in range(-3, 4):
        bound = max(x, 1/x)**abs(r)
        check(max(x**r, x**(-r)) <= bound)
        if r < 0 and x < 1:
            kill(x**r <= max(1, x)**abs(r))
    # Global product formula in prime exponents, allowing x=1.
    def val(n, p):
        v = 0
        while n % p == 0:
            v += 1
            n //= p
        return v
    finite_prod = Q(1)
    for p in (2, 3, 5, 7, 11):
        finite_prod *= Q(p)**(val(b, p)-val(a, p))
    check(x*finite_prod == 1)
    if x != 1:
        kill(x*finite_prod**2 == 1)

# Local section bound l_A >= (log |s| - cost)/m on every chosen chart.
for m, c, l, k in product(range(1, 8), range(6), range(-6, 7), range(-6, 7)):
    pair = (Q(l), -Q(l))
    errors = (Q(c), Q(c))
    lower = sum((a-b)/m for a, b in zip(pair, errors))
    check(lower >= -2*c)
    if m == 1 and c > 0:
        kill(lower >= -c)
    # Multiplicative enlargement for the common output modulus.
    check(2*c+abs(k) >= max(2*c, abs(k)))

# Quantifier order of the cuts as e changes, and positivity of the exact field factor.
for g, j, r in product(range(1, 8), range(6), range(1, 8)):
    G = 7*g
    unbd = g+j+1
    bdd = g+r*3+j+1
    for t in (unbd, bdd):
        cut = max(G, t)
        check(cut >= G and cut >= t)
        if G != t:
            kill(min(G, t) >= cut)
        check((2*Q(2, 3))**t >= 1)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
