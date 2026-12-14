"""Exact contact inequalities, circuit hyperplanes, and conic rank after forced factors."""
from fractions import Fraction as Q
from itertools import product
from math import comb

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


def contours(n, E, theta):
    def L(r):
        return Q(r, n)-Q(r, E)-Q(1, n*E)+theta/E
    mu = Q(E-n*(n+1)-2, n*E)+2*theta/E
    for r in range(1, n+1):
        u = L(r)
        v = L(n+1-r)
        check(u+v-1 == mu)
        if mu > 0 and u <= 1 and v <= 1:
            # Extremal normalized multidegree where both tests are equalities.
            x, y, z = 1-v, 1-u, mu
            check(x+y+z == 1 and x+z == u and y+z == v and min(x, y, z) >= 0)
            if r > 1 and n+1-r > 1:
                kill(z >= mu+Q(1, E*n))
    return mu


for n in range(2, 11):
    lim = n*(n+1)+2
    check(contours(n, lim, Q(0)) == 0)
    kill(contours(n, lim-1, Q(0)) > 0)
    for E in (lim+1, lim+11, 10*n, 100*n):
        contours(n, E, Q(1, 3*n))
for n in range(2, 6):
    for p in (2, 3, 5, 7):
        normals = [v for v in product(range(2), repeat=n) if any(v)]
        check(len(normals) == 2**n-1)
        check(len({tuple(a*b % p for b in row) for row in normals
                   for a in range(1, p)}) == (p-1)*len(normals))
        for mask in range(1, 2**n):
            S = [i for i in range(n) if mask >> i & 1]
            T = [i for i in range(n+1) if i not in S]
            for _ in range(3):
                m = p**3
                # Universal test at length three via the ordinary ring Z / p^3.
                x = [((i+1)**3+mask+_*p+5) % m for i in range(n+1)]
                x[S[-1]] = -sum(x[i] for i in S[:-1]) % m
                x[T[-1]] = -sum(x[i] for i in T[:-1]) % m
                check(sum(x) % m == 0 and sum(x[i] for i in S) % m == 0)


def pmul(a, b, p):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j]+x*y) % p
    return c


def rk(rows, p):
    d = {}
    for row in rows:
        y = [v % p for v in row]
        while any(y):
            i = next(k for k, v in enumerate(y) if v)
            if i in d:
                y = [(u-y[i]*v) % p for u, v in zip(y, d[i])]
            else:
                d[i] = [v*pow(y[i], -1, p) % p for v in y]
                break
    return len(d)


def sub(D, p):
    for a in range(D+1):
        for b in range(D+1-a):
            c = D-a-b
            yield [0]*(b+c)+[comb(c, i) % p for i in range(c+1)]+[0]*(2*a+b)


for p in (2, 3, 5, 7, 11, 17, 31, 101):
    H = [1]
    for row in ([1, 0, 0], [0, 1, 0], [0, 1, 1], [1, 2, 1],
                [1, 1, 0], [1, 1, 1], [0, 2, 1]):
        H = pmul(H, row, p)
    H2 = [0, 0, 0, 1]+[0]*4
    for _ in range(4):
        H2 = pmul(H2, [1, 1], p)
    H2 = pmul(H2, [2, 1], p)
    H2 = pmul(H2, [1, 1, 1], p)
    check(H == H2)
    for D in range(7, 16):
        P = [pmul(H, row, p) for row in sub(D-7, p)]
        check(rk(P, p) == 2*D-13)
        kill(rk(P, p) == 2*D+1)
    for t in range(p):
        v = sum(x*pow(t, i, p) for i, x in enumerate(H)) % p
        check(v == t**3*(1+t)**4*(2+t)*(1+t+t*t) % p)
    # Over a finite field, degree p can vanish on an affine grid without divisibility.
    check(all((t**p-t) % p == 0 for t in range(p)))
    kill((1 % p) == 0)
for a, b in ((5, 27), (1, 1), (2, 7), (10, 3)):
    u = a*a+a*b+b*b
    x, y, z = a*a, a*b, b*(a+b)
    check(x*y*z*(x+y+z)*(x+y)*(x+z)*(y+z)
          == a**4*b**3*(a+b)**4*u*(2*a+b))
    kill(x+z == (a+b)**2)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
