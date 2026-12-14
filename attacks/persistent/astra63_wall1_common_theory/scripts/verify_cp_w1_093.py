"""Exact real correction identities for Frey abscissae plus high precision integral tests."""
from math import gcd, comb
from fractions import Fraction as Q
from sympy import symbols, cancel, expand, factorint
from mpmath import mp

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


x, a, b = symbols("x a b")
F = x*(x-a)*(x+b)
D = (x*x+a*b)**2/(4*F)
check(cancel(4*F*(D-a)-(x*x-2*a*x-a*b)**2) == 0)
check(cancel(4*F*(D+b)-(x*x+2*b*x-a*b)**2) == 0)
check(cancel(D.diff(x)**2*F-4*F.subs(x, D)) == 0)
check(cancel(2*F.diff(x, 2)-F.diff(x)**2/F-4*(x-D)) == 0)
check(cancel(F.diff(x)/x-2*F/x**2-x-a*b/x) == 0)
kill(cancel(F.diff(x)/x-2*F/x**2-x+a*b/x) == 0)
check(expand((x*x-a*a)**2-4*a*x*(x-a)**2-(x-a)**4) == 0)
kill(expand((x*x-a*a)**2+4*a*x*(x-a)**2-(x-a)**4) == 0)


def dup(X, V, a, b):
    return (X*X+a*b*V*V)**2, 4*V*X*(X-a*V)*(X+b*V)


def safe(X, V, a, b):
    return gcd(X, a*b) == gcd(X-a*V, a+b) == 1


for a in range(1, 19):
    for b in range(1, a+1):
        if gcd(a, b) != 1:
            continue
        for V in range(1, 10):
            for i in range(1, 13):
                X = a*V+i
                if gcd(X, V) != 1:
                    continue
                f, g = dup(X, V, a, b)
                check((gcd(f, g) == 1) == safe(X, V, a, b))
                if safe(X, V, a, b):
                    for _ in range(3):
                        check(gcd(f, g) == 1)
                        check(f % 2 == 1 and g % 4 == 0)
                        check(f > a*g and safe(f, g, a, b))
                        f, g = dup(f, g, a, b)
                else:
                    kill(gcd(f, g) == 1)


mp.dps = 78


def correction(a, b, x):
    h = -mp.mpf(b)/a
    theta = mp.asin(mp.sqrt(mp.mpf(a)/x))
    z = mp.ellipf(theta, h)/mp.sqrt(a)
    K = a*(mp.ellipe(h)/mp.ellipk(h)-1)

    def integrand(t):
        return (z-mp.ellipf(t, h)/mp.sqrt(a))*(K-b*mp.sin(t)**2)/mp.sqrt(a+b*mp.sin(t)**2)
    phi = mp.quad(integrand, [0, theta])
    return K, z, phi


def recurrence(a, b, x):
    ans = mp.mpf(0)
    term = mp.mpf(1)/4
    for _ in range(90):
        ans += term*mp.log1p(a*b/x**2)
        if x == a:
            return ans
        x = (x*x+a*b)**2/(4*x*(x-a)*(x+b))
        term /= 4
    return ans


jobs = [(1, 1), (2, 1), (5, 3), (11, 10), (27, 5), (37, 1), (1153, 105)]
seen = 0
for a, b in jobs:
    previous = None
    for x in (mp.mpf(a), a+mp.mpf(1)/37, a+mp.sqrt(a*(a+b)),
              mp.mpf(a+b+1), mp.mpf(a)**3+41, mp.mpf(10)**12+a):
        if previous is not None and x < previous[0]:
            continue
        K, z, phi = correction(a, b, x)
        seen += 1
        check(mp.mpf(b)/(2*mp.sqrt(2)) < K < b)
        check(0 <= phi and phi <= mp.log1p(mp.mpf(b)/a)/4+mp.mpf('1e-65'))
        if previous is not None:
            check(phi <= previous[1])
        previous = (x, phi)
        if abs(x-a-mp.sqrt(a*(a+b))) < mp.mpf('1e-65'):
            val = mp.log1p(a*b/x**2)/4+mp.log1p(mp.mpf(b)/a)/16
        else:
            val = recurrence(a, b, x)
        check(abs(val-phi) < mp.mpf('1e-48'))
        if x > a:
            check(1/x <= z*z <= 1/(x-a))
            check(abs(2*x*phi-K) <= a*b/(x-a))
        else:
            check(abs(4*phi-mp.log1p(mp.mpf(b)/a)) < mp.mpf('1e-64'))
            kill(abs(3*phi-mp.log1p(mp.mpf(b)/a)) < mp.mpf('1e-40'))
        if x > 100*a:
            kill(abs(x*phi-K) <= a*b/(x-a))
print(f"{seen} integral comparisons against independent duplication series")
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
