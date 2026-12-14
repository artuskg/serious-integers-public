"""The complex duplication potential and a finite positive partition."""
from cmath import exp as cexp
from fractions import Fraction as Q
from math import comb, log, exp, floor, pi, sqrt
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


def norm(x, y):
    u = max(abs(x), abs(y))
    return x/u, y/u


def lift(x, y, r):
    return (x*x+r*y*y)**2, 4*x*y*(x-y)*(x+r*y)


def pot(x, y, rho):
    M = max(abs(x), abs(y))
    t = rho if not x else max(0, min(rho, log(M)-log(abs(x))))
    return log(M)-t+(t*t/(2*rho) if rho else 0), t


def key(z, rho):
    if z is None:
        return 0 if rho > 128*log(2) else (-1, 256, 256)
    if abs(z) > 1:
        z = 1/z
        j = -1
        if rho > 128*log(2):
            return 0
    else:
        t = min(rho, -log(abs(z))) if z else rho
        if rho > 128*log(2):
            return min(47, int(48*t/rho))
        j = floor(t/log(2))
        z *= 2**j
    return (j, min(511, floor(256*(1+z.real))),
            min(511, floor(256*(1+z.imag))))


def corner(t, rho):
    a = -t
    b = 0
    U = 2*max(2*a, 2*b-rho)
    V = a+b+max(a, b)+max(a, b-rho)

    def Qlog(A, B):
        w = max(Q(0), min(rho, B-A))
        return max(A, B)-w+(w*w/(2*rho) if rho else 0)
    return Qlog(U, V), 4*Qlog(a, b), U, V


def test_pair(z, w, rho):
    if z == w or key(z, rho) != key(w, rho):
        return 0
    x, y = norm(z, 1)
    X, Y = norm(w, 1)
    f, t = pot(x, y, rho)
    g, u = pot(X, Y, rho)
    det = abs(x*Y-X*y)
    if not det:
        return 0
    check(det <= 2*exp(-min(t, u))*(1+1e-10))
    lower = f+g-log(det)+rho/3-3*log(2)
    check(lower >= (1+rho)/64-1e-10)
    if rho <= 128*log(2):
        check(det <= 2**-6*exp(-min(t, u))*(1+1e-10))
    return 1

for j in range(70):
    rho = Q(j, 3)
    for i in range(-15, 3*j+20):
        t = Q(i, 9)
        lhs, rhs, u, v = corner(t, rho)
        check(lhs == rhs)
        if abs(t-rho/2) <= Q(1, 2):
            check(rhs-v+rho/2 <= Q(1, 2))
        if t <= 1 or t >= rho-1:
            check(rhs-u <= 1)
        if 0 < t < rho:
            kill(rhs == -4*t)
rng = Random(105709)
special = visits = pairs = 0
for j in [0, 1e-9, .25, 1, 1.5, 2, 3, 6, 7.25, 12, 30, 65, 90, 120,
          127.999, 128, 128.01, 130, 200, 260, 310, 400]:
    rho = j*log(2)
    r = 2**(-j)
    for z in (0, 1, -r, 1j*sqrt(r), -1j*sqrt(r), -sqrt(r),
              1j*sqrt(r)*(1+1e-13), 1+1e-14, -r*(1-1e-13)):
        x, y = norm(z, 1)
        F, G = lift(x, y, r)
        q0, t = pot(x, y, rho)
        q1, _ = pot(F, G, rho)
        check(-log(8)-1e-10 <= q1-4*q0 <= log(16)+1e-10)
        special += 1
    for _ in range(1400):
        t = rng.uniform(-3, rho+3)
        z = exp(-t)*cexp(2j*pi*rng.random())
        x, y = norm(z, 1)
        F, G = lift(x, y, r)
        q0, t0 = pot(x, y, rho)
        q1, _ = pot(F, G, rho)
        check(-log(8)-1e-10 <= q1-4*q0 <= log(16)+1e-10)
        check(abs(x) <= exp(-t0)*(1+1e-12))
        b = abs(x*x+r*y*y)
        if b < max(abs(x)**2, r*abs(y)**2)/2:
            check(abs(G) >= 2*abs(x*y)*max(abs(x), abs(y))*max(abs(x), r*abs(y)))
        if rho > 0 and 0 < t0 < rho:
            kill(abs(q0+t0) < t0*t0/(4*rho))
        if rho > 128*log(2):
            w = exp(-t+rng.uniform(-rho/60, rho/60))*cexp(2j*pi*rng.random())
        else:
            w = z*(1+(rng.random()+1j*rng.random())/1000)
        pairs += test_pair(z, w, rho)
        visits += 1
print(f"{special} exceptional abscissae, {visits} complex steps, {pairs} same-cell pairs")
check(pairs > 10000)
check(130*512**2 <= 2**26)
# A single global bucket cannot guarantee positive pair energy.
rho = 256*log(2)
r = 2**-256
z, w = 0, 1
qz, _ = pot(z, 1, rho)
qw, _ = pot(w, 1, rho)
upper = qz+qw+8*log(2)/3+rho/3
kill(upper >= 0)
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact or numerical checks, {kills} adversarial mutations killed")
