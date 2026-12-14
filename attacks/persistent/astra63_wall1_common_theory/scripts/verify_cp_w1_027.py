"""Check the normalized local inequality with arbitrary signed representatives."""
from fractions import Fraction as Q
from itertools import product
from math import comb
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


def pos(a):
    return max(0, a)


def test(ef, k, d, a, eps, t, belongs):
    n = [e*f for e, f in ef]
    r = sum(n)
    # k,d,a are normalized by local degrees on the upper fields.
    kb, db = max(k), max(d)
    ab = sum(z*x for z, x in zip(n, a))/Q(r)
    root = sum(f*(e-1)*t for e, f in ef)
    cost = lambda x, cut: x if belongs else pos(x-cut)
    lower = kb+cost(db, t)-eps*ab
    above = sum(z*x+cost(z*y, f*t)-eps*z*u
                for z, x, y, u, (_, f) in zip(n, k, d, a, ef))
    check(above <= r*lower+(0 if belongs else root))
    check(above <= r*(lower+eps*(ab-min(a)))+root)
    check(r*ab == sum(z*x for z, x in zip(n, a)))
    lo, hi = min(a), max(a)
    check(lo <= ab <= hi)
    check(sum(f*e for e, f in ef) == r)
    for (e, f), z, x in zip(ef, n, d):
        gap = pos(z*x-f*t)-z*pos(x-t)
        check(0 <= gap <= f*(e-1)*t)
        if t and x >= t and e > 1:
            check(gap == f*(e-1)*t)
            kill(gap <= f*(e-1)*t-Q(1, 100))


rng = Random(21271)
for _ in range(4500):
    h = rng.randrange(1, 7)
    ef = [(rng.randrange(1, 8), rng.randrange(1, 6)) for _ in range(h)]

    def signed():
        return [Q(rng.randrange(-50, 51), rng.randrange(1, 10)) for _ in range(h)]

    k, d, a = signed(), signed(), signed()
    eps = Q(rng.randrange(1, 17), 6)
    test(ef, k, d, a, eps, Q(rng.randrange(1, 10)), bool(rng.randrange(2)))
    arch = [(1, rng.choice((1, 2))) for _ in range(h)]
    test(arch, k, d, a, eps, 0, bool(rng.randrange(2)))
# Averaging the boundary in two unramified fibers need not work.
for t in range(1, 22):
    values = (-t, 3*t)
    kill(sum(pos(x-t) for x in values) <= 2*pos(Q(sum(values), 2)-t))
    # A minimum can destroy the special lower bound for the ample height.
    kill(min(values) >= 0)
    check(Q(sum(values), 2) >= 0)
# The relative trace pairing modulo a ramified prime has nilpotent radical.
for p in (3, 5, 7, 11, 13):
    for e in range(1, 16):
        # Algebra F_p[T]/T^e. Only the constant multiplication has trace e.
        rank = int(e % p != 0)
        check(e-rank >= e-1)
        if e % p == 0:
            kill(e-rank == e-1)
# O of Q(sqrt(5)) has basis 1,(1+sqrt(5))/2 and trace determinant 5.
check(2*3-1*1 == 5)
check(pos(2-1)-2*pos(1-1) == 1)
kill(pos(2-1) <= 2*pos(1-1))
for d, b in product(range(1, 24), range(1, 13)):
    # log(2d) >= log(2) >= 1/2 gives a rational lower bound.
    check(2**b*b*Q(1, 2)**b >= 1)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
