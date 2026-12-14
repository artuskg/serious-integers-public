"""Permutation conductor identities, local motion bounds and PARI field checks."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb
from subprocess import run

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


def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    return tuple(a.index(i) for i in range(len(a)))


def moved(a):
    return Q(sum(i != x for i, x in enumerate(a)), len(a))


def odd(a):
    return sum(x > y for j, x in enumerate(a) for y in a[j+1:]) % 2


for n in range(2, 7):
    G = list(permutations(range(n)))
    idx = tuple(range(n))
    for g in G:
        mu = moved(g)
        check((g == idx) == (mu == 0))
        if g != idx:
            check(mu >= Q(2, n))
            if n > 4 and mu == Q(2, n):
                kill(2*mu >= 1)
        if n == 3:
            check(int(g != idx) == mu + Q(odd(g), 3))
        if n <= 4:
            check(int(g != idx) <= 2*mu)
        # Both orbit types of ordered pairs project uniformly.
        for equal in (True, False):
            pairs = [(i, j) for i in idx for j in idx if (i == j) == equal]
            mp = Q(sum((g[i], g[j]) != (i, j) for i, j in pairs), len(pairs))
            check(mu <= mp <= 2*mu)
        if n <= 5:
            h = [u for u in G if u[0] == 0]
            fixed = sum(mul(mul(inv(u), g), u) in h for u in G)
            check(Q(fixed, len(G)) == 1-mu)
    if n >= 3:
        trans = (1, 0)+tuple(range(2, n))
        kill(moved(trans) == 1)

# Wild and tame weights can be mixed. A signed identity holds termwise.
G = list(permutations(range(3)))
for weights in product(range(4), repeat=5):
    left = sum(weights)
    natural = sum(c*moved(g) for c, g in zip(weights, G[1:]))
    sign = sum(c*odd(g) for c, g in zip(weights, G[1:]))
    check(left == natural+Q(sign, 3))
    if sign:
        kill(left == natural)

for p, r in ((2, 2), (2, 3), (3, 2), (5, 2), (7, 1)):
    V = list(product(range(p), repeat=r))
    N = len(V)
    minimum = Q(1)
    for coeffs in product(range(p), repeat=r*r):
        img = [tuple(sum(x*y for x, y in zip(v, coeffs[i*r:i*r+r])) % p
                     for i in range(r)) for v in V]
        if len(set(img)) != N:
            continue
        for b in V:
            fixed = sum(all((u+v) % p == t for u, v, t in zip(w, b, orig))
                        for w, orig in zip(img, V))
            if fixed == N:
                continue
            check(fixed*p <= N)
            minimum = min(minimum, Q(N-fixed, N))
    check(minimum == Q(p-1, p))
    kill(minimum > Q(p-1, p))

# Compute full splitting-field discriminants independently.
out = run(["gp", "-q", "-f", "-s", "64000000"], input="""
for(i=1,2,P=[x^3-2,x^4-x-1][i]; Q=nfsplitting(P); print(poldegree(Q)," ",nfdisc(P)," ",nfdisc(Q)));
""", text=True, capture_output=True, check=True)
check(not out.stderr.strip())
rows = [tuple(map(int, line.split())) for line in out.stdout.splitlines()]
check(rows == [(6, -108, -2**4*3**7), (24, -283, 283**12)])
check(rows[0][2] == rows[0][1]**2*(-3))
check(rows[1][2]**4 == abs(rows[1][1])**(2*24))
kill(rows[1][2]**4 < abs(rows[1][1])**(2*24))
kill(abs(rows[0][2])**3 == abs(rows[0][1])**6)
check(all(283 % i for i in range(2, 17)))
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
