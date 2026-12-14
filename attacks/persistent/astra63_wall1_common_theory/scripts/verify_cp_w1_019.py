"""Exact sign moments, synchronization, mixed-field reduction, and network budgets."""
from itertools import product
from fractions import Fraction as Q
from math import prod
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


rng = Random(7801)
for f in range(1, 7):
    signs = list(product((-1, 1), repeat=f))
    for _ in range(50):
        v = [rng.randint(-4, 4) for _ in range(f)]
        y = [sum(a*b for a, b in zip(r, v)) for r in signs]
        sq = sum(x*x for x in v)
        check(sum(t*t for t in y) == len(y)*sq)
        check(sum(t**4 for t in y) == len(y)*(3*sq**2-2*sum(x**4 for x in v)))
        check(max(map(abs, y)) <= f*max(map(abs, v)))
    if f > 1:
        v = [1]*f
        y = [sum(r) for r in signs[:-1]]
        kill(sum(t*t for t in y) == len(y)*f)


def sync(lengths, cards):
    n = prod(lengths)
    check(all(n % d == 0 for d in cards))
    for d in set(cards):
        counts = [0]*d
        for x in range(n):
            counts[x % d] += 1
        check(len(set(counts)) == 1)
    if max(lengths) % min(lengths):
        kill(all(max(lengths) % d == 0 for d in lengths))


sync([6, 10, 15], [2, 3, 5])
sync([8, 12, 20, 4], [2, 4])
sync([14, 35, 10], [2, 5, 7])

# On the compositum Q(sqrt(2),sqrt(3)), every tested reduction restricts
# to each separate label field. Check scalar determinant identities there.
def roots(a, p):
    return [x for x in range(p) if x*x % p == a]


for p in (23, 47, 73, 97, 167, 193):
    rx = roots(2, p)
    ry = roots(3, p)
    check(len(rx) == 2 and len(ry) == 2)
    for x, y in product(rx, ry):
        for a, r in ((2, x), (3, y)):
            for b, c, h, v in product(range(-2, 3), repeat=4):
                det = ((b+c*r)*(h+v*r)-1) % p
                pair = b*h+a*c*v-1, b*v+c*h
                check(det == (pair[0]+pair[1]*r) % p)
        kill((x+y)**2 % p == 5)
check(roots(2, 7) and not roots(3, 7))
kill(bool(roots(2, 7) and roots(3, 7)))

for s in (2, 3, 11, 10**6):
    for r in (s, s**4):
        S = max(10**10, 128*r)
        X, Y = S**196, S**214
        check(4*r**3*X <= S**200)
        check(4*r**3*S**215 <= S**220)
        check(Q(X, 64*r) >= S**195)
        check(Q(Y, 64*r) > S**211+10)
        check(Q(Y, 4*s*64*s) >= S**211+10)
        # Duplicating the start alphabet at the hub does not give its tighter leak.
        kill(Q(X, 64*r) >= S**211)
        for C, D in ((1, 1), (5, 71), (2**23, 2**13)):
            k = 4*S**4*(C+4*D)
            for t in (1, 3, 101):
                H = k*t
                check(C+D*(3*Q(H, k)+t) <= Q(H, 4*S**4))
            kill(C+4*D <= Q(k-1, 4*S**4))
            kill(C+D*(3*17+1) <= Q(k, 4*S**4))

for p in (2, 3, 5, 7):
    kill(len({i % p for i in range(p+1)}) == p+1)
from math import comb
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
