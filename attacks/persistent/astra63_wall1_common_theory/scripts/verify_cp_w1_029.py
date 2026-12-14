"""Product-formula loss, joint truncation and local divisor comparisons."""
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


rng = Random(12889)
for n in range(1, 11):
    for _ in range(320):
        # Exact local log-absolute-value identity, in a common unit.
        z = [rng.randrange(-20, 21) for i in range(n)]
        one = [rng.randrange(-20, 21) for i in range(n)]
        v = max([0]+z+one)
        selected = [v-min(x, y) for x, y in zip(z, one)]
        rhs = (n+1)*v+sum(max(x, y)-x-y for x, y in zip(z, one))
        check(v+sum(selected) == rhs)
        if z != one:
            kill(v+sum(v-max(x, y) for x, y in zip(z, one)) == rhs)
        # Finite good place with arbitrary multiplicities.
        d, c = rng.randrange(0, 6), rng.randrange(0, 6)
        mult = rng.randrange(1, 13)
        orders = [rng.randrange(mult*(d+c)+1) for i in range(n)]
        joint = int(any(orders))
        check(joint <= min(d, 1)+c)
        if sum(x > 0 for x in orders) > 1:
            kill(sum(x > 0 for x in orders) == joint)
        # Pole comparison on bounded charts for numerator and denominator.
        u, w = rng.randrange(0, 15), rng.randrange(0, 15)
        check(max(0, w-u) == w-min(u, w))
        if min(u, w):
            kill(max(0, w-u) == w)
        # Any residual effective contribution is subtracted once.
        rho = rng.randrange(1, 36)
        p, residual, factor = rng.randrange(30), rng.randrange(16), rng.randrange(1, 10)
        hA = Q(p+residual, factor)
        eps = Q(rho, 53)
        eta = min(Q(1, 2), eps/factor)
        check(eta*p <= eps*hA)
        if not residual and factor > 1 and p:
            kill(eps*p <= eps*hA)
# A prime is counted once even when many selected linear forms vanish.
for n in range(1, 6):
    for prime in (2, 3, 5, 7):
        for digits in product(range(1, 7), repeat=n):
            z = [1+prime*x for x in digits]
            check(all(gcd(a, prime) == 1 and (a-1) % prime == 0 for a in z))
            check(any((a-1) % prime == 0 for a in z))
            if n > 1:
                kill(sum((a-1) % prime == 0 for a in z) == 1)
# Boundary at infinity. x,1/x coordinates exchange uniformly.
for x in range(-35, 36):
    check(min(x, -x) <= 0)
    check(max(x, 0)-max(-x, 0) == x)
    if x > 0:
        kill(max(0, x) == max(0, -x))
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
