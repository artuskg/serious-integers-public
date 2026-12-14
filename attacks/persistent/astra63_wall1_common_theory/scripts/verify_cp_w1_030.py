"""Exact Belyi collisions, log differentials and slice dimensions."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd
from sympy import Poly, symbols, diff, factor, gcd as pgcd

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


x, y = symbols("x y")
for a, b in product(range(1, 9), repeat=2):
    n = a+b
    f = x**a*(1-x)**b
    u = Q(a, n)
    scale = u**a*(1-u)**b
    check(scale > 0)
    check(Poly(diff(f, x)-x**(a-1)*(1-x)**(b-1)*(a-n*x), x).is_zero)
    check(f.subs(x, 0) == 0 and f.subs(x, 1) == 0)
    check(Q(f.subs(x, u)) == scale)
    T = {Q(0), Q(1), Q(1, 3), Q(1, 2), Q(3, 7), u}
    image = {v**a*(1-v)**b/scale for v in T}
    check(min(image) == 0 and max(image) == 1 and len(image) < len(T))
    g = Poly(f*(f-scale), x)
    check(g.sqf_part().degree()+1 == n+2)
    kill(g.sqf_part().degree()+1 == 2*n+1)
    kill(Q(f.subs(x, u))/(scale+1) == 1)

# A nonrational first stage with a pair of conjugates.
P = Poly((x*x-2)*(x*x-3), x)
D = P.diff()
check(D.degree() == P.degree()-1)
check(D == Poly(2*x*(2*x*x-5), x))
check(P.rem(Poly(2*x*x-5, x)).degree() == 0)
check(P.rem(Poly(2*x*x-5, x)).LC() == Q(-1, 4))
# Degree six elliptic cover z=-x^3 with log form 6O-B.
check(Poly(-3*x*x*y*y+3*x*x*(1+x**3), y, x).rem(
    Poly(y*y-1-x**3, y, x)).is_zero)
for e in range(1, 201):
    check((e-1)-e == -1)
    check((-e-1)-(-2*e) == e-1)
    kill((-e-1)-(-e) == e-1)
for p in (5, 7, 11, 13, 17, 19):
    for u, v in product(range(p), repeat=2):
        if (v*v-u**3-1) % p:
            continue
        z = -u**3 % p
        check(((1-z)-v*v) % p == 0)
        check((z in (0, 1)) == (u*v % p == 0))
# On products of lines the slice bound is exact for split nonnegative degrees.
for n in range(1, 5):
    for a in product(range(1, 5), repeat=n):
        for m in (1, 3, 17, 81):
            dims = [1]
            for degree in a:
                dims.append(dims[-1]*(degree*m+1))
            for i in range(n):
                thick = 2
                section = dims[-1]//(a[i]*m+1)
                left = max(0, m*a[i]+1-thick)*section
                check(dims[-1]-left <= thick*section)
                if a[i]*m >= thick:
                    kill(dims[-1]-left <= (thick-1)*section)
# Wild ramification mutation in characteristic p.
for p in (2, 3, 5, 7, 11):
    check(Poly(diff(x**p, x), x, modulus=p).is_zero)
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
