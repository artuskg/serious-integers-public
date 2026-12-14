"""Labelwise triangular moments and the Fourier inversion test."""
from fractions import Fraction as Q
from math import comb, gcd, cos, pi, log, floor
from random import Random
from sympy import factorint, mobius, divisors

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


def contact(X, V, a, b, p, e):
    r = 0 if a*b % p == 0 else a
    return min(vp(X-r*V, p), e)


def vp(m, p):
    if m == 0:
        return 10**7
    v = 0
    while m % p == 0:
        m //= p
        v += 1
    return v



def bern(t):
    x = t % 1
    return x*x-x+Q(1, 6)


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

def tri(t):
    z = t % 1
    return 2*min(z, 1-z)


def label_contacts(a, b, x):
    X, V = x.numerator, x.denominator
    return gcd(X, a), gcd(X, b), gcd(X-a*V, a+b)


def label_phases(label, a, b, x):
    ans = {}
    for p, e in factorint(label).items():
        h = 2 if p == 2 else 0
        E = e-2*h
        if E <= 0:
            continue
        t = contact(x.numerator, x.denominator, a, b, p, e)
        ans[p] = (E, Q(min(E, max(0, t-h)), 2*E))
    return ans

for d in range(1, 120):
    for r in range(d):
        t = Q(r, d)
        check(tri(t) == Q(1, 2)+bern(2*t)-4*bern(t))
        if bern(t):
            kill(tri(t) == Q(1, 2)+bern(2*t)-2*bern(t))
for n in range(1, 401):
    odd = [int(r) for r in divisors(n) if r % 2]
    check(sum(mobius(r) for r in odd) == int(n & (n-1) == 0))
    if n % 2:
        check(sum(Q(int(mobius(r)), r*r*(n//r)**2)
                  for r in odd) == int(n == 1))
        if n > 1:
            kill(sum(Q(1, r*r*(n//r)**2) for r in odd) == 0)
# Direct numerical inversion with an absolute tail bound.
top = 501
mu = [(r, int(mobius(r))) for r in range(1, top, 2)]
for d in range(1, 46):
    for r in range(d):
        t = Q(r, d)
        approx = -pi*pi/4*sum(m*(float(tri(k*t))-.5)/k**2 for k, m in mu)
        check(abs(approx-cos(2*pi*float(t))) <= pi*pi/8/(top-1))
        if abs(approx) > .1:
            kill(abs(approx+cos(2*pi*float(t))) <= pi*pi/8/(top-1))
rng = Random(101073)
paths = 0
dyadic = 0
for _ in range(1200):
    a, b = sorted((rng.randint(1, 500), rng.randint(1, 500)), reverse=True)
    if gcd(a, b) != 1:
        continue
    x = Q(rng.randint(-500, 700), rng.randint(1, 40))
    if x in (0, a, -b):
        continue
    pts = multiple(x, a, b, 13)
    if not pts or 0 in pts[1:]:
        continue
    labels = (a, b, a+b)
    phases = [label_phases(L, a, b, x) for L in labels]
    for n, y in enumerate(pts[1:], 1):
        contacts = label_contacts(a, b, y)
        X, V = y.numerator, y.denominator
        A, B, C = contacts
        check(X % (A*B) == 0)
        check((X-a*V) % (A*C) == 0)
        check((X+b*V) % (B*C) == 0)
        for L, g, pp in zip(labels, contacts, phases):
            core = 1
            for p, (E, theta) in pp.items():
                num = E*tri(n*theta)
                check(num.denominator == 1)
                core *= p**int(num)
            check(g % core == 0 and g//core in (1, 2, 4, 8, 16))
            if g != core:
                dyadic += 1
                kill(core == g)
        m = max(abs(X), a*V)
        check(max(abs(X), abs(X-a*V), abs(X+b*V)) <= 2*m)
    paths += 1
print(f"{paths} multiplication paths, {dyadic} dyadic differences")
check(dyadic > 100)
for j in range(1, 10001):
    delta = j/10000
    m = floor(1/delta)
    check(3*m**(-1/3) <= 4*delta**(1/3)+1e-12)
check(14*(2**(2/3)+4)+2*log(2) < 80)
check(1.5/pi+4/(pi**2) < 1)
check(145*pi*pi < 1500)
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact or numerical checks, {kills} adversarial mutations killed")
