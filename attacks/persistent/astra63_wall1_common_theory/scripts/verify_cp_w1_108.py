"""Coordinate-independent elliptic pair baseline at every complex place."""
from math import log, comb, pi, exp, floor, sqrt
from cmath import exp as cexp, sqrt as csqrt
from random import Random
from sympy import symbols, factorint, expand, discriminant, resultant, cancel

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


def lift(x, y, delta):
    return (x*x-delta*y*y)**2, 4*x*y*(x-y)*(x-delta*y)


def pot(x, y, rho):
    M = max(abs(x), abs(y))
    t = rho if not x else max(0, min(rho, log(M)-log(abs(x))))
    return log(M)-t+(t*t/(2*rho) if rho else 0), t


def cell(z, rho):
    if rho < log(8):
        inv = abs(z) > 1
        w = 1/z if inv else z
        return inv, min(131071, floor(65536*(1+w.real))), min(131071, floor(65536*(1+w.imag)))
    u = min(rho, max(0, -log(abs(z)))) if z else rho
    if rho > 128*log(2):
        return min(47, int(48*u/rho))
    if abs(z) > 1:
        j, w = -1, 1/z
    else:
        j = floor(u/log(2))
        w = 2**j*z
    return j, min(511, floor(256*(1+w.real))), min(511, floor(256*(1+w.imag)))

def norm(x, y):
    d = max(abs(x), abs(y))
    return x/d, y/d


x, u, a, b, c, h, t = symbols("x u a b c h t")
f = x**3+a*x**2+b*x+c
F = f.diff(x)**2-4*(2*x+a)*f
G = 4*f
H = f.subs(x, h*u+t)/h**3
A = (3*t+a)/h
W = H.diff(u)**2-4*(2*u+A)*H
check(cancel(F.subs(x, h*u+t)-h**4*W-t*h**3*4*H) == 0)
kill(cancel(F.subs(x, h*u+t)-h**4*W) == 0)
check(cancel(G.subs(x, h*u+t)-h**3*4*H) == 0)
check(expand(resultant(F, G, x)-256*discriminant(f, x)**2) == 0)
check(cancel(discriminant(f, x)-h**6*discriminant(H, u)) == 0)
kill(cancel(discriminant(f, x)-h**3*discriminant(H, u)) == 0)
rng = Random(108417)
phase = [0, .2, 1, 2, 2.5, 3, 3.1, 25, 75, 127, 128, 129, 175, 240, 350, 390]
types = [0, 0, 0]
visited = 0
for k in phase:
    rho = k*log(2)
    r = 2**(-k)
    for _ in range(35):
        # Half of the lens of normalized complex root triples.
        lo = r/2
        hi = min(1, 1/(2*r))
        s = rng.uniform(lo, hi)
        delta = r*(s+1j*sqrt(1-s*s))
        check(r <= abs(1-delta)+1e-12 and abs(1-delta) <= 1+1e-12)
        z0 = abs(1-delta+delta*delta)
        J = max(0, 8*log(2)+3*log(z0)+2*rho-2*log(abs(1-delta))) if z0 else 0
        check(1+J <= 12*(1+rho))
        check(rho <= 2+J/2)
        check(43*log(2)+4*rho <= 48*(1+J))
        zs = [0, 1, delta, csqrt(delta), -csqrt(delta), 1+1e-10, delta*(1+1e-10)]
        zs += [exp(rng.uniform(-rho-4, 5))*cexp(2j*pi*rng.random()) for _ in range(44)]
        for z in zs:
            x, v = norm(z, 1)
            p, q = lift(x, v, delta)
            a, t = pot(x, v, rho)
            b, _ = pot(p, q, rho)
            if rho >= log(8):
                check(-log(8)-1e-10 <= b-4*a <= log(16)+1e-10)
            else:
                check(max(abs(p), abs(q)) >= 2**(-16))
            visited += 1
            if rho < log(8):
                w = z+1e-7*cexp(2j*pi*rng.random())
                idx = 0
            elif rho <= 128*log(2):
                w = z*(1+1e-4*cexp(2j*pi*rng.random()))
                idx = 1
            else:
                w = z*exp(rng.uniform(-rho/60, rho/60))*cexp(2j*pi*rng.random())
                idx = 2
            if z == w or cell(z, rho) != cell(w, rho):
                continue
            y, u = norm(w, 1)
            d = abs(x*u-y*v)
            if not d:
                continue
            if rho < log(8):
                lower = -12*log(2)-log(d)-8*log(2)/12
            else:
                b, _ = pot(y, u, rho)
                lower = a+b-2*log(2)-log(d)-8*log(2)/12+rho/3
            check(lower >= (1+J)/1024)
            types[idx] += 1
print(f"{visited} complex duplications, {types} same-cell tests")
check(min(types) > 5000)
check(2*131072**2 <= 2**35)
kill(1+8*log(2)-2*log(1e-9) <= 12*(1-log(1-1e-9)))
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} symbolic or numerical checks, {kills} adversarial mutations killed")
