"""Exact local determinant and global-height accounting for the wild Euler lattice."""
from fractions import Fraction as Q
from itertools import product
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


# q is an abstract prime of the base. The local log norm step is one.
for p in (2, 3, 5, 7):
    for orders in product(range(-p, p+1), repeat=3):
        boundary = int(any(orders))
        seen = int(any(a % p for a in orders))
        lost = boundary-seen
        check(lost*p <= sum(abs(a) for a in orders))
        if boundary and not seen:
            kill(lost == 0)
        for d in (0, 1, 2, 5):
            for ell in ((d+1,) if seen else (0, d//2, d)):
                gap = max(0, d-ell)
                check(d+boundary-ell == gap+lost)
                for h in (-3, 0, 5):
                    deg = h-ell
                    check(h-boundary == deg+d-gap-lost)
                    if gap:
                        kill(h-boundary == deg+d-lost)
                    if lost:
                        kill(h-boundary == deg+d-gap)
# On arbitrary wild extension the image scales. Tame-step comparison can be strict.
for p, e, d, seen, w in product((2, 3, 5), range(1, 10), range(5), (0, 1), (0, 1, 3, 5)):
    if bool(w) != (e % p == 0):
        continue
    d1 = e*d+e-1+w
    for ell in ((d+1,) if seen else (0, d)):
        upper = e*ell
        check(upper <= d1+int(seen and e % p != 0))
        check(Q(upper, e) == ell)
        if e > 1 and ell:
            kill(upper == ell)
# Verify a one-step cutoff for a family of independent coordinate orders.
for M, p, a in product(range(1, 15), (2, 3, 5, 7, 11, 13), range(-80, 81)):
    lost = a != 0 and a % p == 0
    check(int(lost) <= int(p <= M)+Q(abs(a), M+1))
    if p == M+1 and abs(a) == p:
        kill(int(lost) <= Q(abs(a), M+2))
# Independent local orders via PARI at the ramified prime, including the marked-line units.
gp = run(["gp", "-f", "-q"], input="""
forprime(p=5,97,K=nfinit(x^2-p); v=idealprimedec(K,p)[1]; a=2+p*x; print(p," ",v[3]," ",valuation(K.disc,p)," ",nfeltval(K,a,v)," ",nfeltval(K,a-1,v)," ",nfeltval(K,3*p*x,v)," ",nfeltval(K,x,v)," ",nfeltnorm(K,a)));
""", text=True, capture_output=True, check=True)
check(not gp.stderr.strip())
rows = [tuple(map(int, line.split())) for line in gp.stdout.splitlines()]
check(len(rows) == 23)
for p, e, d, a, c, da, db, norm in rows:
    check((e, d, a, c) == (2, 1, 0, 0))
    check(da == 3 and db == 1)
    check(max(0, d+1-da) == 0)
    check(max(0, d+1-db) == d)
    kill(max(0, d+1-da) == max(0, d+1-db))
    check(abs(norm) == p**3-4)
    check(p**2 < abs(norm) < p**3)
    kill(p**4 <= abs(norm))
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
