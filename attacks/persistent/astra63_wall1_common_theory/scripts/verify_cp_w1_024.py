"""Verify elliptic marks, transition slopes and contact margins exactly."""
from fractions import Fraction as Q
from math import comb
from random import Random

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


rng = Random(725)
marks = ((5, 3, 0, 0), (0, 0, 1, 4), (0, 0, 4, 1), (0, 2, 0, 0))
check(all(sum(col) == 5 for col in zip(*marks)))
for E in range(60, 189):
    for s in (1, 3, 20, 5000):
        K = E+s
        for rho in (Q(0), Q(1, K*100), Q(1, K*K)):
            def excess(j):
                return sum(Q(sum(u)-1, 3)-Q(sum(u), E)+K*(rho-j)
                           for u in marks)-5*(1-j)
            cutoff = (1-Q(60, E)+12*K*rho)/(3*(4*K-5))
            check(excess(cutoff) == 0)
            if E > 60:
                check(excess(rho+Q(1, 732*K)) > 0)
                kill(excess(cutoff+Q(1, K)) > 0)
            elif rho == 0:
                kill(excess(0) > 0)


def hensel(y0, f, df, p, length):
    a = y0
    for h in range(1, length):
        a = (a-f(a)*pow(df(a), -1, p**(h+1))) % p**(h+1)
    check(f(a) % p**length == 0)
    return a


def sections(x, y):
    return (-2, 2*(x+1), -x*(y+1), x*(y-1))


def at_infinity(u, v):
    w = 1-v*v
    return (-2*u**5, 2*u**3*(w+u*u), -w*w*(1+v), w*w*(1-v))


def order(a, p, length):
    return sum(a % p**j == 0 for j in range(1, length+1))


for p in (5, 7, 11, 13, 17, 19, 29):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    for z in (1, 2, 3):
        t = p*z
        mod = p**8
        v = hensel(0, lambda v: v-t**3-v**3, lambda v: 1-3*v*v, p, 8)
        x = hensel(-1, lambda x: x**3+1-t*t, lambda x: 3*x*x, p, 8)
        values = [at_infinity(t, v)]
        for sign in (1, -1):
            y = hensel(sign, lambda y: y*y-1-t**3, lambda y: 2*y, p, 8)
            values.append(sections(t, y))
        values.append(sections(x, t))
        for u, target in zip(values, marks):
            check(sum(u) % mod == 0)
            check(tuple(order(a, p, 8) for a in u) == target)
            kill(tuple(order(a, p, 8) for a in u) == target[::-1])
    # The h-th slot transition on the two free-coordinate charts.
    for a in range(1, p):
        for b in range(1, p):
            if (b*b-a**3-1) % p:
                continue
            for h in (1, 2, 3):
                mod = p**(h+1)
                x = a+p*rng.randrange(p**h)
                y = hensel(b, lambda y: y*y-1-x**3, lambda y: 2*y, p, h+1)
                z = rng.randrange(1, p)
                xp = x+z*p**h
                yp = hensel(b, lambda y: y*y-1-xp**3, lambda y: 2*y, p, h+1)
                deriv = 3*a*a*pow(2*b, -1, p) % p
                check((yp-y-deriv*z*p**h) % mod == 0)
                kill((yp-y-(deriv+1)*z*p**h) % mod == 0)
                u, v = x*pow(y, -1, mod) % mod, pow(y, -1, mod)
                check((v-u**3-v**3) % mod == 0)
                for c, d in zip(at_infinity(u, v), sections(x, y)):
                    check((c-u**5*d) % mod == 0)
                check((2*y*y-3*x**3-(3-y*y)) % mod == 0)
                # omega = dx/(2y) = du/(3v^2-1) on the overlap.
                check((y-x*deriv-y*y*(3*v*v-1)*pow(2*b, -1, p)) % p == 0)

check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
