"""Universal ghost calculation for endpoint perturbations and exact W_2 obstructions."""
from math import comb
from random import Random
from itertools import product
from sympy import Poly, symbols, ZZ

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


x = symbols("x")
Z = Poly(0, x, domain=ZZ)
rng = Random(3131)


def poly(c):
    return Poly(c, x, domain=ZZ)


def reduce_poly(f):
    return Poly.from_dict({k: int(v) % p for k, v in f.terms()}, x, domain=ZZ)


def ghost(A, h):
    return sum((A[i]**(p**(h-i))*p**i for i in range(h+1)), Z)


def operation(a, b, kind):
    out = []
    for h in range(s):
        left, right = ghost(a, h), ghost(b, h)
        z = (left+right if kind == "+" else
             left-right if kind == "-" else left*right)
        z -= sum((out[i]**(p**(h-i))*p**i for i in range(h)), Z)
        out.append(z.exquo_ground(p**h))
    return tuple(reduce_poly(f) for f in out)


def normal(g):
    lo, hi = {}, {}
    for step in range(1, n+1):
        for i in range(n+1-step):
            j = i+step
            a = g[i, j]
            for k in range(i+1, j):
                a = operation(a, operation(lo[i, k], hi[k, j], "*"), "-")
            t = wt[j]-wt[i]
            lo[i, j] = a[:t]+zero[t:]
            hi[i, j] = zero[:t]+a[t:]
    return lo


def leading(v):
    return all(all(not z or a >= p**h for (a,), z in f.terms())
               for h, f in enumerate(v))


for p, s, wt in ((2, 2, (0, 1, 1, 2)), (3, 2, (0, 1, 2)),
                 (2, 3, (0, 1, 2, 3)), (3, 3, (0, 1, 2, 3)),
                 (2, 4, (0, 1, 2, 3, 4))):
    n = len(wt)-1
    zero = (Z,)*s
    pairs = [(i, j) for i in range(n) for j in range(i+1, n+1)]
    for trial in range(15):
        left = {0} | {j for j in range(1, n) if rng.randrange(2)}
        g, X = {}, {}
        for i, j in pairs:
            g[i, j] = tuple(poly(rng.randrange(p)) for _ in range(s))
            if i in left and j not in left and (i, j) != (0, n):
                g[i, j] = zero
            X[i, j] = tuple(poly(rng.randrange(p)*x**(p**h))
                             if h < wt[j]-wt[i] else Z for h in range(s))
        Y = {}
        for i, j in pairs:
            value = operation(g[i, j], X[i, j], "+")
            for k in range(i+1, j):
                value = operation(value, operation(g[i, k], X[k, j], "*"), "+")
            Y[i, j] = value
        out = normal(Y)[0, n]
        check(leading(operation(out, g[0, n], "-")))
        kill(leading(operation(out, operation(g[0, n],
             (poly(1),)+zero[1:], "+"), "-")))

for p in (2, 3, 5, 7, 11):
    s = 2
    wt, n = (0, 1, 2), 2
    zero = (Z, Z)
    for a, b in product(range(p), repeat=2):
        x0 = (poly(a), poly(1))
        y0 = (poly(b), poly(1))
        shift = (poly(x), Z)
        # Relative mask has arbitrary top entry and generic lower perturbation.
        Y = {(0, 1): x0, (1, 2): operation(y0, shift, "+"),
             (0, 2): operation(x0, shift, "*")}
        out = normal(Y)[0, 2]
        expected = (Z, poly(-pow(a, p, p) % p))
        tail = operation(out, expected, "-")
        check(leading(tail) == (a*b % p == 0))
        check(tail[1].nth(1) % p == a**p*b**(p-1) % p)
        if a*b:
            kill(leading(tail))
# Independent variables defeat cancellation between two indirect paths.
for p in (3, 5, 7):
    for a in range(1, p):
        check((a+(p-a)) % p == 0)
        kill((a**p) % p == 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
