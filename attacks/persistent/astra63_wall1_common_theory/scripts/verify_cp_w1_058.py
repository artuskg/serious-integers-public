"""Exact local normalization, selection, step and extension tests for the logarithmic menu."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb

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


# Select the first bounded chart using log coordinates. Both membership and bound scale.
def select(charts, budget):
    return next(i for i, c in enumerate(charts) if c is not None and max(c) <= budget)


for n, budget in product(range(1, 8), range(5)):
    for x, y in product(range(-4, 7), repeat=2):
        charts = (None, (x, -y), (y, -x), (0, 0))
        larger = [None if c is None else tuple(n*u for u in c) for c in charts]
        idx = select(charts, budget)
        check(select(larger, n*budget) == idx)
        if n > 1 and budget > 0 and x == budget and y == 0:
            kill(select(larger, budget) == idx)

# At a good place, equations have order sum(j*r_j).
for r in range(1, 6):
    for ords in product(range(4), repeat=r):
        d = sum((i+1)*a for i, a in enumerate(ords))
        step = int(any(ords))
        check(min(d, 1) == step)
        for k in (-11, -1, 0, 3):
            jac = k+d
            check(k+d-min(d, 1) == jac-step)
        if sum(a > 0 for a in ords) > 1:
            kill(sum(a > 0 for a in ords) == step)
        if d > 1:
            kill(d == step)

# Signed errors at bad places and infinity. A missing lower bound is fatal.
for M, t, over, flag in product(range(4), (0, 1, 3), (0, 1), (0, 1)):
    for a in range(-M, 8):
        counted = 0 if over else min(a, t)
        check(abs(counted-t*flag) <= M+t)
        if t == 0 and a < 0 and not over:
            kill(counted == 0)
        if M == 2 and a == -2 and flag and not over:
            kill(abs(counted-t*flag) <= t)

# Mixed local degrees, arbitrary splitting and signed logarithmic Jacobian.
splittings = list(product(range(1, 5), repeat=2))
for k in range(1, 4):
    for sp in combinations_with_replacement(splittings, k):
        d = sum(e*f for e, f in sp)
        for j, flag in product((-7, 0, 4), (0, 1)):
            upper = sum(Q(e*f*j-f*flag, d) for e, f in sp)
            lower = j-flag
            charge = sum(Q(f*(e-1), d) for e, f in sp)
            check(upper-lower == flag*charge)
            check(0 <= upper-lower <= charge)
            if flag and charge:
                kill(upper == lower)
                kill(upper-lower == sum(Q(e*f*(e-1), d) for e, f in sp))
            if not flag and charge:
                kill(upper-lower == charge)
# A two-stage lift, testing the exact tower decomposition with nontrivial residue degrees.
for e, f, a, b, flag in product(range(1, 7), range(1, 5), range(1, 7), range(1, 5), (0, 1)):
    t = Q(f*b*(e*a-1), e*f*a*b)
    s = Q(f*(e-1), e*f)
    r = Q(f*b*(a-1), e*f*a*b)
    check(t == s+r)
    check(t-flag*r == s+(1-flag)*r)
    if a > 1 and e > 1:
        kill(t == s+Q(a-1, a))

# At the split node chart h=u^2(t^2-d), overlap of two nonunits still costs one.
for p in (3, 5, 7, 11, 13):
    for m in range(1, 6):
        u, t = p**m, 1+p**(m+1)
        h = u*u*(t*t-1)
        check(h % (p**(3*m+1)) == 0 and h % (p**(3*m+2)) != 0)
        kill(int(u % p == 0)+int((t*t-1) % p == 0) == 1)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(pow(p, 3, p) != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
