"""Exact annihilator descent examples and connected-conic restriction ranks."""
from itertools import product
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


def rank(rows, p):
    a = [[v % p for v in row] for row in rows]
    if not a:
        return 0
    t = 0
    for j in range(len(a[0])):
        piv = next((i for i in range(t, len(a)) if a[i][j]), None)
        if piv is None:
            continue
        a[piv], a[t] = a[t], a[piv]
        b = pow(a[t][j], -1, p)
        a[t] = [x*b % p for x in a[t]]
        for i in range(len(a)):
            if i != t:
                c = a[i][j]
                a[i] = [(u-c*v) % p for u, v in zip(a[i], a[t])]
        t += 1
    return t


def restriction(D):
    for i in range(D+1):
        for j in range(D+1-i):
            k = D-i-j
            v = [0]*(2*D+1)
            for l in range(k+1):
                v[j+k+l] += comb(k, l)
            yield v


for D in range(1, 12):
    A = list(restriction(D))
    check(len(A) == (D+1)*(D+2)//2)
    for p in (2, 3, 5, 7, 11, 23, 43):
        check(rank(A, p) == 2*D+1)
        check(len(A)-rank(A, p) == comb(D, 2))
        for a, b in product(range(1, 5), repeat=2):
            r = [a**(2*D-j)*b**j for j in range(2*D+1)]
            out = [sum(v*x for v, x in zip(row, r)) % p for row in A]
            truth = [(a*a)**i*(a*b)**j*(a*b+b*b)**(D-i-j) % p
                     for i in range(D+1) for j in range(D+1-i)]
            check(out == truth)
    if D >= 2:
        kill(comb(D, 2) > len(A)-(2*D+1))
    for t in range(1, 2*D+2):
        n = 2*D-t+1
        van = [[pow(a, j, 43) for j in range(2*D+1)] for a in range(n)]
        check(2*D+1-rank(van, 43) == t)
        longer = van+[[pow(n, j, 43) for j in range(2*D+1)]]
        kill(2*D+1-rank(longer, 43) >= t)


for p in (7, 17, 23, 31, 41, 47, 71, 73, 89):
    roots = [x for x in range(p) if x*x % p == 2]
    check(len(roots) == 2)
    x = roots[0]
    # A rotating line of coefficient vectors (1, sqrt(2) mod p).
    for a, b in product(range(-5, 6), repeat=2):
        if a == b == 0:
            continue
        c = a*a-2*b*b
        check(c != 0)
        if c % p:
            check((a+b*x) % p != 0)
    kill(all((1+b*x) % p == 0 for b in (1, 2)))
    for y in roots:
        # The chosen reduction kills t-y on one conjugate only.
        vals = [(z-y) % p for z in roots]
        check(any(vals) and not all(vals))
        kill(all(vals))
    for s in (1, 2, 3, 4):
        y, power = x, p
        for _ in range(s-1):
            y += power*(-((y*y-2)//power)*pow(2*y, -1, p) % p)
            power *= p
        check((y*y-2) % (p**s) == 0 and y % p == x)

for p in (2, 3, 5, 7, 11):
    vectors = list(product(range(p), repeat=2))
    normals = [(1, i) for i in range(p)]+[(0, 1)]
    good = lambda k: any(all((x*a+y*b) % p for a, b in normals[:k])
                         for x, y in vectors)
    check(good(p-1))
    kill(good(p+1))
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(any((p**2*pow(t, p**2-1, p)) % p for t in range(p)))
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
