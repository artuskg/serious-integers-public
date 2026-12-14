"""Common-system descent, network estimates, and relative field-cost accounting."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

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


for f in range(1, 7):
    rows = list(product((-1, 1), repeat=f))
    for v in product(range(-1, 2), repeat=f):
        vals = [sum(a*b for a, b in zip(v, row)) for row in rows]
        norm = sum(a*a for a in v)
        check(sum(x*x for x in vals) == len(rows)*norm)
        check(sum(x**4 for x in vals) == len(rows)*(3*norm**2-2*sum(a**4 for a in v)))
    if f > 1:
        kill(sum(x[0]*x[1] for x in rows[:-1]) == 0)

# A whole linear system may be needed at one prime, and one conjugate alone can miss.
for p in (2, 3, 5, 7, 11, 13, 17):
    dirs = [(1, a) for a in range(p)] + [(0, 1)]
    for a, b in dirs:
        check(any((a*x+b*y) % p for x, y in dirs))
        kill(all((a*x+b*y) % p for x, y in dirs))
    kill(any(all((a*x+b*y) % p for x, y in dirs) for a, b in dirs))
for p in (7, 17, 23, 31, 41, 47, 71):
    root = next(j for j in range(p) if j*j % p == 2)
    for a, b in product(range(-3, 4), repeat=2):
        if (a*a-2*b*b) % p == 0:
            continue
        for c, d in product(range(-2, 3), repeat=2):
            expected = 2*(a*c+2*b*d)
            vals = [(a+b*u)*(c+d*u) for u in (root, -root)]
            check((sum(vals)-expected) % p == 0)
            if expected % p:
                check(any(v % p for v in vals))
    kill((root-root) % p != 0)
    check(2*root % p != 0)
    for k in range(1, 7):
        M = p**k
        root = (root-(root*root-2)*pow(2*root, -1, M*p)) % (M*p)
        check((root*root-2) % (M*p) == 0)
kill(any((x*x+1) % 7 == 0 for x in range(7)))

# Absolute bounds and fourth-power class, using an integer upper scale for log degree.
for r in (1, 2, 3, 5):
    for ell in (1, 2, 7, 12, 101, 521):
        for c in (1, 2, 11):
            e = c**r*ell**r
            u = c*ell
            check((u-1)**r < e <= u**r)
            for delta in (0, 1, 10, 50000):
                W = ell**2*(ell+u)*(1+delta+ell)
                Kcost = (28*ell)**2*(28*ell+u)*(1+2*delta+14*ell+28*ell)
                check(Kcost <= 28**3*43*W)
                check(W <= 2*(1+c)*ell**4*(1+delta))
                check(W >= ell*(1+delta))
                if ell > 1:
                    kill(ell**2*(ell+ell**2)*(1+ell) <= ell**4)
for s in (2, 7, 31, 10**6):
    for r in (1, 2, 3, 7):
        a = 1+(s-1)*max(2*s*(s-1), comb(r+s, r+1))
        S = max(10**10, 64*a)
        X, B = S**196, S**200
        Y = Q(S**214)*(1+Q(1, 8*a))
        check(4*a**3*X <= B and 4*a**3*Y <= S**20*B)
        check(X >= 64*a*S**195 and Y >= 64*a*S**211)
        for p, q in product((1, 3, 29, 97), repeat=2):
            k = 4*S**4*(p+4*q)
            check(Q(p+4*q, k) == Q(1, 4*S**4))
            kill(Q(p+4*q, k-1) <= Q(1, 4*S**4))

# Radical contraction over a prime, with any splitting pattern listed by (e,f).
for g in range(1, 5):
    for factors in product(((1, 1), (1, 2), (2, 1), (3, 2), (7, 1)), repeat=g):
        n = sum(a*b for a, b in factors)
        loss = Q(sum((a-1)*b for a, b in factors), n)
        check(1-Q(sum(b for a, b in factors), n) == loss)
        if loss > 0:
            kill(loss == 0)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
