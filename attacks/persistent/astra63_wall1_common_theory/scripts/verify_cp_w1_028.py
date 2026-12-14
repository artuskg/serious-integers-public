"""Exact finite analogues of embedding detection, fees and weighted field changes."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd
from random import Random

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


rng = Random(3568)
# Trace evaluations on conjugates in Q(sqrt(2)) with one fixed reduction.
for p in (7, 17, 23, 31, 41, 47, 71, 73):
    root = next(t for t in range(p) if t*t % p == 2)
    for degree in range(1, 6):
        for _ in range(95):
            ca = [rng.randrange(-15, 16) for _ in range(degree+1)]
            tx = [rng.randrange(-15, 16) for _ in range(2)]
            vals = [sum(ca[i]*pow(t, i, p) for i in range(degree+1)) % p
                    for t in (root, -root)]
            trace = sum((tx[0]+tx[1]*t)*v for t, v in zip((root, -root), vals))
            rational = sum(2*ca[i]*(tx[i % 2])*2**((i+1)//2)
                           for i in range(degree+1))
            check((trace-rational) % p == 0)
            if trace % p:
                check(any(vals))
    # The conjugate cannot be fixed to the initial one.
    kill((root-root) % p != 0)
    check((-root-root) % p != 0)
    # One form must work for the whole finite set of labels.
    for m in range(1, min(p, 8)):
        forbidden = {(1, t) for t in range(m)}
        check(sum(all((a*x+y) % p for x, y in forbidden)
                  for a in range(p)) == p-m)
    # Over F_p exactly p+1 lines through the origin cover the plane.
    kill(any(y % p != 0 and all((x+t*y) % p for t in range(p))
             for x, y in product(range(p), repeat=2)))
# The tower size bound h^2 b^4 >= 1+h log b uses log b <= b.
for h in range(1, 24):
    for b in range(2, 46):
        check(h*h*b**4 >= 1+h*b)
        check(164+1+h*b <= 165*(1+h*b))
        for delta in (0, 1, 17, 10**9):
            check(h*h*b**4*(1+delta+1+h*b) >= (1+h*b)*(1+delta))

for _ in range(1700):
    factors = [(rng.randrange(1, 13), rng.randrange(1, 17))
               for _ in range(rng.randrange(1, 6))]
    n = sum(e*f for e, f in factors)
    up = Q(sum(f for e, f in factors), n)
    increase = Q(sum((e-1)*f for e, f in factors), n)
    check(0 < up <= 1 and up+increase == 1)
    for mass in (Q(1), Q(9, 5), Q(3, 2)):
        check(sum(Q(e*f, n)*mass for e, f in factors) == mass)
        check(up*mass+increase*mass == mass)
    if up < 1:
        kill(up >= 1)
        kill(up+increase/2 >= 1)

for E in range(20, 101):
    s = 10**6+E
    rho = Q(1, 100*E)
    S = max(s, E, 10**10)
    check(s+3 <= S*S and Q(1, S**3) <= rho and Q(1, S) <= Q(1, E))
    for k in (8, 101, 2304):
        # ceiling m for (k+2)/rho, and the row-aspect input.
        m = (k+2)*100*E
        for t in (100*E-1, 100*E, 100*E+1, 10**11+13):
            check((k+1)*t+1 <= m*(int(rho*t)+1))
            if t % (100*E):
                kill((k+2)*t <= m*int(rho*t))
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
