"""Folded contacts of all multiples from two chords on a split cubic."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random
from sympy import symbols, expand, cancel, factorint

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


def val(a, p):
    if not a:
        return 10**7
    if p == 2:
        u, v = abs(a.numerator), a.denominator
        return (u & -u).bit_length()-(v & -v).bit_length()
    def get(n):
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        return v
    return get(a.numerator)-get(a.denominator)


def fold(u, E):
    return min(u % (2*E), -u % (2*E))


def clip(r, E, h):
    return min(E, max(0, r-h))


def doubled(x, d, g):
    return (x*x-d*g)**2/(4*x*(x-d)*(x-g))


def pair(x, y, d, g):
    s = (2*(x+y)*(x*y+d*g)-4*(d+g)*x*y)/(x-y)**2
    t = (x*y-d*g)**2/(x-y)**2
    return s, t



x, y, d, g = symbols("x y d g")
F = lambda z: z*(z-d)*(z-g)
s, t = pair(x, y, d, g)
check(cancel(s-2*((F(x)+F(y))/(x-y)**2+d+g-x-y)) == 0)
check(cancel(t-s*s/4+4*F(x)*F(y)/(x-y)**4) == 0)
kill(cancel(t-s*s/4-4*F(x)*F(y)/(x-y)**4) == 0)
check(cancel(doubled(x, d, g)-F(x).diff(x)**2/(4*F(x))-d-g+2*x) == 0)
check(cancel(doubled(x, d, g)-doubled(d*g/x, d, g)) == 0)
check(cancel(pair(d*g/x, y, d, g)[1]-d*d*g*g/t) == 0)
kill(cancel(pair(d*g/x, y, d, g)[1]-t) == 0)

rng = Random(960715)
pairs = 0
for p in (2, 3, 5, 7, 11):
    h = val(Q(4), p)
    for e in range(2*h+1, 2*h+14):
        E = e-2*h
        d = Q(p**e*(1+2*p))
        g = Q(1+p)
        units = [1, -1, 1+p, 1+p**2, 1+p**4, -1+p**3]
        for r, q in product(range(-3, e+4), repeat=2):
            for _ in range(2):
                x = Q(p)**r*rng.choice(units)
                y = Q(p)**q*rng.choice(units)
                if x in (d, g) or y in (d, g) or x == y or x*y == d*g:
                    continue
                S, T = pair(x, y, d, g)
                # Newton hull of Z^2-SZ+T for the two summed abscissae.
                lo = min(val(S, p), Q(val(T, p), 2))
                hi = val(T, p)-lo
                U, V = clip(r, E, h), clip(q, E, h)
                actual = sorted((clip(lo, E, h), clip(hi, E, h)))
                want = sorted([abs(U-V), fold(U+V, E)])
                check(actual == want)
                check(clip(val(doubled(x, d, g), p), E, h) == fold(2*U, E))
                if p == 2 and e > 5 and min(r, q) > 2 and max(r, q) < e-2:
                    naive = sorted([clip(lo, e, 0), clip(hi, e, 0)])
                    if abs(r-q) != min(naive):
                        kill(naive == sorted([abs(r-q), fold(r+q, e)]))
                pairs += 1
print(f"{pairs} two-chord Newton polygons")
# Direct multiplication at many rational abscissae. The ordinate may
# generate a quadratic field and cancels in the symmetric recurrence.
paths = 0
for p in (2, 3, 5, 7):
    h = val(Q(4), p)
    for E in (1, 2, 3, 4, 5, 9, 13):
        e = E+2*h
        d, g = Q(p**e), Q(-1)
        for r in range(e+1):
            x = Q(p**r*(1+2*p))
            P, T = x, doubled(x, d, g)
            t = clip(val(x, p), E, h)
            for k in range(2, 15):
                check(clip(val(T, p), E, h) == fold(k*t, E))
                if k*t > E and t:
                    kill(clip(val(T, p), E, h) == k*t)
                if not P or T == x:
                    break
                P, T = T, pair(x, T, d, g)[1]/P
            paths += 1
print(f"{paths} multiple paths")
for E in range(1, 70):
    for x in range(2*E):
        for n in range(1, 45):
            t, u = fold(x, E), fold(n*x, E)
            check(sorted([abs(t-u), fold(t+u, E)]) ==
                  sorted([fold((n-1)*x, E), fold((n+1)*x, E)]))
# A dyadic witness where omitting the shift fails.
x, d, g = Q(2**3), Q(2**9), Q(-1)
check(val(doubled(x, d, g), 2) == 4)
kill(val(doubled(x, d, g), 2) == 6)
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
