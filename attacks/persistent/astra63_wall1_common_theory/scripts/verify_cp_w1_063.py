"""Bare modulus envelopes, endpoint tests, finite reduction, and a genuine nonmonotone example."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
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


# Feasibility on one coordinate and attainment with the global slope constraint.
for n in range(5):
    for vals in combinations_with_replacement(range(-4, 5), 3):
        lo, hi = max(vals)-n, min(vals)+n
        choices = [a for a in range(-10, 11) if all(abs(a-b) <= n for b in vals)]
        check(bool(choices) == (lo <= hi))
        if choices:
            check((min(choices), max(choices)) == (lo, hi))
            if min(vals) != max(vals):
                kill(max(choices) == max(vals)+n)
    for a, b, c, d in product(range(-3, 4), repeat=4):
        if a > b or c > d:
            continue
        feasible = [(x, y) for x in range(a, b+1) for y in range(c, d+1) if x+y >= -n]
        check(bool(feasible) == (b+d >= -n))
        if feasible:
            goal = max(-n, a+c)
            check(goal == min(x+y for x, y in feasible))
            ratio = Q(goal-a-c, b+d-a-c) if b+d != a+c else 0
            check(0 <= ratio <= 1 and (a+(b-a)*ratio)+(c+(d-c)*ratio) == goal)
            if a+c < -n:
                kill(goal == a+c)

# Exact affine endpoint and omitted-place tests. Signed local values are allowed.
for j, a, z, L, k in product(range(1, 9), range(-4, 5), range(-3, 4), range(4), (1, 3, 8)):
    err = lambda eps: z-eps*a-k*(8+eps)*L
    left, right = Q(1, j+1), Q(1, j)
    mid = (2*left+right)/3
    check(err(mid) <= max(err(left), err(right)))
    if err(left) > err(right):
        kill(err(mid) <= err(right))
    if a >= -L:
        check(err(9) <= err(1))
for x, t, e, f in product(range(-6, 10), (0, 1, 3), range(1, 8), range(1, 6)):
    check(x-max(0, x-t) <= t)
    loss = max(0, e*f*x-f*t)-e*f*max(0, x-t)
    check(0 <= loss <= f*(e-1)*t)
    if x < 0 and t == 0:
        kill(x == max(0, x-t))
    if e > 1 and t and x >= t:
        kill(loss == 0)

# Restrict modulus tests using integer powers. gamma is the forced prime divisor.
for gamma in range(1, 16):
    for m in range(1, 45):
        n0 = m*gamma
        for i in range(m, 3*m+5):
            n = gamma*i
            g = gcd(n, n0)
            check(g >= gamma)
            if n**3*gamma >= n0**4:
                check(n0**4 <= n**3*g)
            if n % n0 == 0:
                check(n0**4 <= n**3*g)
            if gamma == 1 and m == 12 and i == 13:
                kill(n0**4 <= n**3*g)
# In Q(sqrt 5), phi^5=(11+5 sqrt(5))/2 lies strictly between 11 and 12.
check((22-11)**2 < 5*5**2 < (24-11)**2)
check(gcd(5, 2*3*13) == 1)
check(Q(13, 2) > Q(13, 12)**5)
kill(Q(13, 2) <= Q(13, 12)**5)


def residual(n):
    value = 1
    for p in (2, 3, 5, 7, 11, 13):
        a = int(p == 13)
        while n % p == 0:
            n //= p
            a += 1
        value *= p**max(0, a-1)
    return value


check((residual(12), residual(13)) == (2, 13))
kill(residual(13) <= residual(12))
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
