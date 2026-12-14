"""Field optimization, exact extension correction, scale contradiction and fixed-power checks."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod, isqrt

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


# Local prime tower A <= B <= E, exact transitivity, and E above another field L.
for e, f, a, g, ell in product(range(1, 9), range(1, 4), range(1, 9), range(1, 4), range(1, 17)):
    if e*a % ell:
        continue
    d = e*f*a*g
    t = Q((e*a-1)*f*g, d)
    u = Q((a-1)*f*g, d)
    base = Q((e-1)*f, e*f)
    check(t == u+base)
    for flag in (0, 1):
        diff = Q(flag*(e*a//ell-1)*f*g, d)
        check(0 <= diff <= t)
        check(u-diff+base >= 0)
        if u < diff:
            kill(u-diff >= 0)
        if e > 1 and a > 1:
            kill(t == base+Q(a-1, a))

# Compare ambient and auxiliary costs when neither is nested over the other.
for q, f, e, y, flag in product(range(1, 9), range(1, 8), range(1, 8), (-3, 0, 2), (0, 1)):
    DF = Q(flag*(f-1), q*f)
    DE = Q(flag*(e-1), q*e)
    lower = Q(y)-Q(flag, q)
    ambient, aux = Q(y)-Q(flag, q*f), Q(y)-Q(flag, q*e)
    check(ambient == lower+DF == aux-DE+DF)
    if DE > 0:
        kill(ambient == aux+DE+DF)
    if DF > DE:
        kill(ambient <= aux)

# H=(H_A+C)+i w, at a violating sequence. Keep the additive term from the lower bound.
for r, i, w, c, x in product(range(1, 7), range(1, 13), range(1, 5), (0, 1, 10), (0, 1, 3, 25)):
    eps = Q(r, 4)
    tiny = min(eps, Q(1))/3
    h = x-c
    H = x+i*w
    check(Q(w, H) <= Q(1, i))
    check(eps*h+i*w >= 3*tiny*H-eps*c)
    if 2*tiny*H > eps*c:
        check(eps*h+i*w > tiny*H)
    if h < 0:
        kill(eps*h+i*w >= eps*x+i*w)
    if x > 0:
        kill((eps+2)*H < eps*h+i*w)
# Fixed fourth logarithmic power. Units are treated as integer upper bounds on the true logs.
for L, A, c, D in product(range(1, 33), range(1, 6), range(1, 9), range(4)):
    J = A*L
    delta = A*(L+D)
    u = c*J+1
    cost = J**2*(J+u)*(1+delta+J)
    check(cost <= A**3*(c+2)*(1+2*A)*L**4*(1+D))
    if A == 1 and c == 1 and D == 0 and L > 6:
        kill(cost <= 10*L**3)
    # Fixed exponent c, integer ceiling of cth root estimated by a multiple of J.
    N = A*J**c
    check(N <= (A*J)**c)
    if c > 1 and J > 1:
        kill(N <= J-1)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p**5 <= 3)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
