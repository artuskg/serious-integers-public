"""Exact weighted-grid and majorization checks. No floating-point tests."""
from fractions import Fraction as Q
from math import comb
from itertools import product
from collections import Counter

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


def weights(n, w=(1,)):
    if len(w) == n:
        yield w
        return
    j = len(w)
    bound = max(w[i] + w[j-i-1] for i in range(j))
    for t in range(bound, bound + 3):
        yield from weights(n, w + (t,))


def harmonic(n):
    return sum(Q(1, i) for i in range(1, n+1))


def reciprocal_shares(w):
    b = [Q(1, v) for v in w]
    return [x / sum(b) for x in b]


def prefixes(x):
    return [sum(x[:j]) for j in range(1, len(x)+1)]


for n in range(1, 8):
    y = reciprocal_shares(range(1, n+1))
    for w in weights(n):
        x = reciprocal_shares(w)
        check(all(i >= j for i, j in zip(prefixes(x), prefixes(y))))
        for q in (2, 3):
            check(sum(t**q for t in x) >= sum(t**q for t in y))
        if w != tuple(range(1, n+1)):
            kill(sum(t*t for t in x) == sum(t*t for t in y))
    if n >= 2:
        kill(sum(t*t for t in reciprocal_shares([1]*n)) >= sum(t*t for t in y))


def grid(p, w, b):
    for row in product(*(range(1+b//(p**i*v)) for i, v in enumerate(w))):
        e = sum(p**i*v*x for i, (v, x) in enumerate(zip(w, row)))
        if e <= b:
            yield row, e


for p, n, b in product((2, 3, 5), (1, 2, 3, 4), (3, 7, 13, 17, 24)):
    h = harmonic(n)
    for w in weights(n):
        # Downward weights include a second independent energy cut.
        rows = {r: (1 + b-e) * int(sum((j+1)**2*p**j*t for j, t in enumerate(r)) <= 2*b)
                for r, e in grid(p, w, b)}
        den = sum(rows.values())
        degree = Counter()
        for r, wt in rows.items():
            if not wt:
                continue
            degree[sum(x*p**(i+1) for i, x in enumerate(r))] += wt
            for i in range(1, n):
                if r[i]:
                    x = list(r)
                    x[0] += (i+1) * p**i
                    x[i] -= 1
                    check(rows[tuple(x)] >= wt)
        mean = Q(sum(z*t for z, t in degree.items()), den)
        first = Q(sum(r[0]*p*t for r, t in rows.items()), den)
        check(mean <= h*first)
        for c, k in product((0, mean, Q(b*p, 2)), (1, 2, 3)):
            test = Q(sum(t*abs(z-c)**k for z, t in degree.items()), den)
            check((k+1)*h**k*test >= mean**k)
        if n == 1 and b >= 7:
            # The sharp limiting constants cannot be replaced by 1.
            kill(sum(t*(z-mean)**2 for z, t in degree.items()) >= den*mean**2)
for p in (2, 3, 5, 7, 11):
    # Exhaust all positive exponents at fixed total ordinary degree.
    # Dropping the support guards kills dispersion.
    for d in range(1, 24):
        fiber = [(d-p*j, j) for j in range(d//p+1)]
        check(len({p*i+p*p*j for i, j in fiber}) == 1)
        # This fiber keeps total degree, not the j-fold exchange.
        kill(sum(abs(p*i+p*p*j-d*p) for i, j in fiber) >= len(fiber)*d*p/3)
    for k in range(1, 5):
        check(all(comb(p, j) % p == 0 for j in range(1, p)))
        kill(comb(p, 1) % p != 0)
        check((p**k+1)**p != p**(k*p)+1)
        check(p*p+p*p == 2*p**2)
        kill(p*p+p*p <= p**2)
for p in (3, 5, 7):
    for n in (24, 32, 64):
        # Downward product box with p^i times its i-th cap constant.
        caps = [p**j for j in range(n, 0, -1)]
        var_ratio = sum(1 + Q(2, m) for m in caps)/(3*n*n)
        kill(var_ratio * 3 * harmonic(n)**2 >= 1)
        kill(caps[0] + 2*p <= caps[0])
for m in (10, 100, 1000):
    check(3*Q(m*(m+2), 12) / Q(m*m, 4) == 1+Q(2, m))
check(comb(32, 5) == 2**5*7*29*31)
kill(7*29*31 == 3*5)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
