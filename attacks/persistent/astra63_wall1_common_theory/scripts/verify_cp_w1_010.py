"""Primitive tangent synthesis and local/global width. Integer arithmetic only."""
from fractions import Fraction as Q
from math import comb, gcd, prod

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


def primes(z):
    out = []
    i = 2
    while i*i <= z:
        if z % i == 0:
            out.append(i)
            while z % i == 0:
                z //= i
        i += 1
    if z > 1:
        out.append(z)
    return out


def det(r, v):
    return r[0]*v[1]-r[1]*v[0]


def in_lattice(r, v):
    return sum(v) == 0 and all(t % (abs(z)//prod(primes(abs(z)))) == 0
                               for z, t in zip(r, v))


def layers(a, b):
    c = a+b
    r = (a, b, -c)
    n = a*b*c
    ps = primes(n)
    rad = prod(ps)
    d = n//rad
    vec = [0, 0, 0]
    for p in ps:
        i, = [j for j in range(3) if r[j] % p == 0]
        k = (i+2) % 3
        j = (i+1) % 3
        m = p if p != 2 else 3
        v = [(z-z**m)//p for z in r]
        s = sum(v)
        check(p*s == c**m-a**m-b**m)
        check(s % r[k] == 0)
        kill(in_lattice(r, v))
        v[k] -= s
        check(in_lattice(r, v))
        check(all((p*v[t]) % r[t] == 0 for t in range(3)))
        check(p*v[i]//r[i] % p == 1)
        kill(v[i] % r[i] == 0)
        w = det(r, v)
        check(p*w % n == 0)
        check((p*w//n*r[k]) % p == 1)
        check(gcd(abs(w), n) == n//p)
        check(w == r[i]*v[j]-r[j]*v[i])
        h = r[k]*pow(rad//p, -1, p) % p
        for t in range(3):
            vec[t] += h*v[t]
        if p != 2:
            kill((v[i]+r[i]//p) % r[i] == 0)
        else:
            kill(((r[i]-r[i]**m) % (p*r[i])) == 0)
    check((det(r, vec)-d) % n == 0)
    z = (det(r, vec)-d)//n
    vec[1] -= z*b*c
    vec[2] += z*b*c
    k = (vec[0]+a//2)//a
    vec = tuple(u-k*t for t, u in zip(r, vec))
    check(in_lattice(r, vec))
    check(det(r, vec) == d)
    check(all(gcd(abs(t), abs(u)) == abs(t)//prod(primes(abs(t))) for t, u in zip(r, vec)))
    lam = [Q(v, x) for x, v in zip(r, vec)]
    check(lam[1]-lam[0] == max(lam)-min(lam) == Q(c, rad))
    check(lam[2]-lam[0] == Q(b, rad))
    for m in (-3, -1, 0, 1, 2):
        x = [m*t-2*z for t, z in zip(vec, r)]
        check(in_lattice(r, x))
        check(det(r, x) == m*d)
        if m:
            kill(abs(det(r, x)) < d)
    if (a, b) == (5, 27):
        check(vec == (-2, 18, -16))
        kill(rad == gcd(n, comb(32, 5)))
        bad = [(t-t**2)//2 for t in r]
        kill(any(sum(bad) % r[k] == 0 for k in (0, 1)))
    return vec


for a in range(1, 48):
    for b in range(1, 46):
        if gcd(a, b) == 1:
            layers(a, b)
for a, b in ((1, 2**10-1), (2**9, 3**6), (3, 125), (1, 1)):
    layers(a, b)
for a, b in ((1, 2), (2, 3), (5, 27), (7, 9), (8, 1), (27, 5)):
    v = layers(a, b)
    r = (a, b, -a-b)
    n = a*b*(a+b)
    for i in range(-23, 24):
        for j in range(-20, 21):
            x = (i, j, -i-j)
            if in_lattice(r, x):
                w = det(r, x)
                d = n//prod(primes(n))
                check(w % d == 0)
                u = [s-w//d*t for s, t in zip(x, v)]
                check(all(r[0]*z == u[0]*y for z, y in zip(u, r)))
                check(u[0] % r[0] == 0)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
