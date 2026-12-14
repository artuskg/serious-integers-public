"""Exact quadratic-field height witnesses, divisors and twelve quintic equations."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, gcd, isqrt
from sympy import Poly, symbols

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


def ordq(a, p):
    if not a:
        raise ArithmeticError
    e = 0
    while a % p == 0:
        e += 1
        a //= p
    return e


def sqtimes(n, exceptions):
    for p in exceptions:
        if n % p == 0 and ordq(n, p) % 2 == 1:
            n //= p
    return isqrt(n)**2 == n


x = Q(3)
r = Q(2)
for i in range(7):
    a, b = x.numerator, x.denominator
    check(gcd(a, b) == 1 and 7*r*r == x**3+1)
    check(sqtimes(b, (7,)))
    check(sqtimes(a+b, (3, 7)))
    check(gcd(a+b, a*a-a*b+b*b) in (1, 3))
    check(a*(a+b)*r != 0)
    if i:
        check(ordq(b, 2) == 2*i+2)
        kill(ordq(b, 2) == 2*i)
    z = 3*x*x/(14*r)
    xx = 7*z*z-2*x
    rr = z*(x-xx)-r
    check(xx == x*(x**3-8)/(4*(x**3+1)))
    kill(7*rr*rr == xx**3-1)
    x, r = xx, rr

a, b, c, x, y = symbols("a b c x y")
labels = (a, b, c, -a-b-c)
distinct = set()
for A, B, C, D in permutations(labels):
    f = Poly((A+B)**5-4*A**3*C*D, a, b, c)
    form = tuple(f.monic().terms())
    distinct.add(form)
    check(f.total_degree() == 5)
check(len(distinct) == 12)
kill(len(distinct) == 24)
for m in range(3, 42, 2):
    A, B, C, D = (-2, 2*(x+1), -x*(y+1), x*(y-1))
    F = (A+B)**(m+2)-4*A**m*C*D
    check(Poly(F-2**(m+2)*x**2*(x**m+1-y**2), x, y).is_zero)
    kill(Poly(F-2**(m+2)*x**2*(x**m-1-y**2), x, y).is_zero)
    for j in range(1, 9):
        t = 4**j
        n = t**m+1
        check(isqrt(n)**2 != n)
        check(gcd(n, t) == 1 and n % (t+1) == 0)
        check(n <= 2*t**m)
    for eps in (Q(1, 5), Q(1, 11), Q(1, 91)):
        for loss in (Q(0), Q(1, 100), Q(1, 10)):
            u = 1-eps-loss
            margin = (1-eps)*Q(m+2, 2)-1-u*Q(m, 2)
            check(margin == (m*loss-2*eps)/2)
            check((margin > 0) == (m*loss > 2*eps))
            if not loss:
                kill(margin > 0)

for p in (5, 7, 11, 13):
    for u, v in product(range(p), repeat=2):
        if (v*v-u**3-1) % p:
            continue
        z = (-2, 2*(u+1), -u*(v+1), u*(v-1))
        check(sum(z) == 0)
        check(((z[0]+z[1])**5-4*z[0]**3*z[2]*z[3]) % p == 0)
        check((any(i % p == 0 for i in z)) == (u*(u+1) % p == 0))
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
