"""Exact discrete Bernoulli energy and all finite height losses."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd
from random import Random
from sympy import factorint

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


def bern(t):
    x = t % 1
    return x*x-x+Q(1, 6)


def energy(xs, d):
    size = len(xs)
    h = [0]*d
    for x in xs:
        h[x % d] += 1
    running = 0
    totals = []
    for n in h:
        running += n*d-size
        totals.append(running)
    assert running == 0
    # totals/d are partial sums of the centered histogram.
    return Q(d*sum(t*t for t in totals)-sum(totals)**2, d**3)


def multiple(x, a, b, top):
    # x((j+1)P)x((j-1)P) via a product of two chords.
    t = (x*x+a*b)**2/(4*x*(x-a)*(x+b))
    pts = [None, x, t]
    for j in range(3, top+1):
        if t == x or not pts[-2]:
            return None
        t = (x*t+a*b)**2/(x-t)**2/pts[-2]
        pts.append(t)
    return pts


def contact(X, V, a, b, p, e):
    r = 0 if a*b % p == 0 else a
    return min(vp(X-r*V, p), e)


def loss(t, e, p):
    base = Q(t*(2*e-t), 4*e)
    if p != 2:
        return base
    if e <= 4:
        if (e, t) == (2, 1):
            return Q(5, 8)
        return min(Q(t, 2), Q(e, 4))
    E = e-4
    r = min(E, max(0, t-2))
    return Q(min(t, 2), 2)+Q(r*(2*E-r), 4*E)


def step(t, e, p):
    if not t:
        return (0, 0)
    if p != 2:
        return (2*t, 2*min(t, e-t))
    if t == e:
        return (2*e, 0)
    if 2*t == e:
        return (2*t+2, e)
    d = min(4*t, 2*e)
    w = min(d, 2*t+2)
    return (w, min(e, d-w))


def dup(X, V, a, b):
    return (X*X+a*b*V*V)**2, 4*X*V*(X-a*V)*(X+b*V)


def vp(m, p):
    if m == 0:
        return 10**7
    v = 0
    while m % p == 0:
        m //= p
        v += 1
    return v



rng = Random(970029)
samples = 0
for d in range(1, 51):
    for r in range(d):
        t = Q(r, d)
        check(bern(t+Q(1, d))-2*bern(t)+bern(t-Q(1, d)) ==
              Q(2, d*d)-Q(2*int(r == 0), d))
    check(sum(bern(Q(r, d)) for r in range(d)) == Q(1, 6*d))
    for m in (1, 2, 3, 5, 8, 11, 16, 26):
        for _ in range(5):
            xs = [rng.randrange(-3*d, 3*d+1) for _ in range(m)]
            U = energy(xs, d)
            lhs = sum(bern(Q(x-y, d)) for x in xs for y in xs)
            check(lhs == Q(m*m, 6*d*d)+2*U/d)
            check(U >= Q(d*d-gcd(m, d)**2, 12*d))
            check((U == 0) == (len({sum(x % d == i for x in xs)
                                      for i in range(d)}) == 1))
            check(U == energy([-x+1 for x in xs], d))
            if U:
                kill(lhs == Q(m*m, 6*d*d)-2*U/d)
            kill(lhs == 2*U/d)
            samples += 1
print(f"{samples} exact histograms")
for m in range(1, 150):
    for d in range(1, 90):
        xs = [r for r in range(d) for _ in range((r+1)*m//d-r*m//d)]
        check(len(xs) == m)
        check(energy(xs, d) == Q(d*d-gcd(m, d)**2, 12*d))
        if gcd(m, d) > 1:
            kill(energy(xs, d) == Q(d*d-1, 12*d))
print("13261 sharp lower bounds attained")
for e in range(1, 61):
    for t in range(e+1):
        for p in (2, 3, 5):
            h = 2 if p == 2 else 0
            E = max(0, e-2*h)
            u = min(E, max(0, t-h))
            core = Q(u*(2*E-u), 4*E) if E else 0
            xi = loss(t, e, p)-core
            check(0 <= xi <= int(p == 2))
            if E:
                check(core == E*(Q(1, 6)-bern(Q(u, 2*E))))
            if p == 2 and xi:
                kill(core == loss(t, e, p))
tested = 0
finite = 0
for a, b in product(range(1, 22), repeat=2):
    if gcd(a, b) != 1:
        continue
    fs = factorint(a*b*(a+b))
    for x in (Q(1, 3), Q(-2, 5), Q(7, 2), Q(a+5), Q(-b-8)):
        pts = multiple(x, a, b, 11)
        if not pts or 0 in pts[1:]:
            continue
        ns = sorted(rng.sample(range(-5, 7), 7))
        m = len(ns)
        for p, e in fs.items():
            ts = [0]+[contact(z.numerator, z.denominator, a, b, p, e)
                      for z in pts[1:]]
            h = 2 if p == 2 else 0
            E = max(0, e-2*h)
            u = min(E, max(0, ts[1]-h))
            theta = Q(u, 2*E) if E else Q(0)
            d = theta.denominator
            U = energy([i*theta.numerator for i in ns], d)
            lhs = Q(0)
            for i in ns:
                for j in ns:
                    if i == j:
                        continue
                    t = ts[abs(i-j)]
                    r = min(E, max(0, t-h))
                    core = Q(r*(2*E-r), 4*E) if E else Q(0)
                    lhs += core
                    check(core == E*(Q(1, 6)-bern((i-j)*theta)))
                    finite += 1
            check(lhs == E*(Q(m*m, 6)*(1-Q(1, d*d))-2*U/d))
            if d > 1:
                kill(lhs == E*(Q(m*m, 6)-2*U/d))
        tested += 1
print(f"{tested} abscissae, {finite} ordered local pairs")
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))
check(energy([0, 1, 2, 3], 4) == 0)
kill(energy([0, 1, 2, 2], 4) == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
