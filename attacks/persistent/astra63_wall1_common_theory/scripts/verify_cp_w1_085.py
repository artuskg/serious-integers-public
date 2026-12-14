"""Exact descent for discriminant-square elliptic curves and a stable line of order five."""
from fractions import Fraction as Q
from math import gcd, isqrt, comb
from sympy import symbols, expand, cancel, Poly, factorint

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


x, m, c, A, C, t = symbols("x m c A C t")
F = x**4-2*A*x**2-8*C*x+A*A
G = 4*(x**3+A*x+C)
r = Poly(F-(m-x)*G, x).rem(Poly(x*x-m*x+c, x)).as_expr()
check(expand(r-((m**3-6*c*m-2*m*A-4*C)*x+5*c*c-c*m*m-2*c*A-4*m*C+A*A)) == 0)
kill(expand(r-((m**3-6*c*m-2*m*A+4*C)*x+5*c*c-c*m*m-2*c*A-4*m*C+A*A)) == 0)
g = (t*t-2)/(4*t*t+1)
a = -3*(t*t-3*t+1)/(4*t*t+1)
b = (4*t*t-18*t+19)/(4*(4*t*t+1))
check(cancel(4*b-1+6*g+2*a) == 0)
check(cancel(5*g*g-g-2*g*a-4*b+a*a) == 0)
check(cancel((a+1-g)/(1-4*g)-t) == 0)
z = 4*t-11
check(cancel(1728*4*a**3/(4*a**3+27*b*b)-(z*z+10*z+5)**3/z) == 0)
check(expand((x*x+10*x+5)**3-1728*x-(x*x+4*x-1)**2*(x*x+22*x+125)) == 0)
kill(expand((x*x+10*x+5)**3-1728*x-(x*x+4*x-1)**2*(x*x+22*x-125)) == 0)
check(expand((x+11)**2+4-(x*x+22*x+125)) == 0)
check(expand((x+2)**2-5-(x*x+4*x-1)) == 0)

X = x+22+125/x
psi = lambda T: (T-44-16/T)/4
dup = (x*x-125)**2/(4*x*(x*x+22*x+125))
check(cancel(psi(X)-dup) == 0)
check(cancel(psi(-16/X)-dup) == 0)
check(cancel(dup.subs(x, 125/x)-dup) == 0)
kill(cancel(psi(16/X)-dup) == 0)
check(expand((44+4*x)**2+64-16*(x*x+22*x+125)) == 0)
check(expand((x-22)**2-500-(x*x-44*x-16)) == 0)

sq16 = {k*k % 16 for k in range(16)}
for d in (2, -2):
    for u in range(16):
        for v in range(16):
            if u % 2 or v % 2:
                h = d*u**4-44*u*u*v*v-(16//d)*v**4
                kill(h % 16 in sq16)
for u in range(1, 125):
    if u % 5:
        continue
    for v in range(1, 25):
        if v % 5 == 0:
            continue
        h = u*v*(u*u+22*u*v+125*v*v)
        z = 5 if u % 25 else 25
        check(h % (z*z) == 0)
        kill((h//(z*z)) % 5 in (0, 1, 4))

exceptions = set()
for u in range(1, 400):
    for v in range(1, 201):
        if u % 5 == 0 or gcd(u, v) != 1:
            continue
        H = max(u, v)
        f, g = (u*u-125*v*v)**2, 4*u*v*(u*u+22*u*v+125*v*v)
        check(16 % gcd(f, g) == 0)
        if min(u, v)*(u*u+22*u*v+125*v*v) <= 500 and u*v % 2:
            exceptions.add((u, v))
            w = u*v*(u*u+22*u*v+125*v*v)
            kill(isqrt(w)**2 == w)
        else:
            check(g//gcd(f, g) > 125*H)
        for r in (Q(u, v), Q(125*v, u)):
            check(max(r.numerator, r.denominator) <= 125*H)
check(exceptions == {(k, 1) for k in (1, 3, 7, 9, 11)})
kill(gcd((1-125)**2, 4*(1+22+125)) < 16)
kill(gcd((5**2-125)**2, 4*5*(5**2+22*5+125)) <= 16)

# Primitive sums and independent discriminant-square equations.
a, b = symbols("a b")
D = 16*a*a*b*b*(a+b)**2
c4 = 16*(a*a+a*b+b*b)
c6 = -64*(b-a)**3-288*(b-a)*a*b
check(expand(c4**3-c6**2-1728*D) == 0)
kill(expand(c4**3-c6**2+1728*D) == 0)
for i in range(1, 101):
    for k in range(i, 101):
        if gcd(i, k) > 1:
            continue
        h = Q(256*(i*i+i*k+k*k)**3, (i*k*(i+k))**2)
        s = h-1728
        check(s >= 0 and isqrt(s.numerator)**2 == s.numerator)
        check(isqrt(s.denominator)**2 == s.denominator)
        check((s == 0) == (i == k))
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
