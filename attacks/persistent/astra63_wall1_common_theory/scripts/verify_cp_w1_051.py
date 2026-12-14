"""Relative jets over a cubic over Q(i), collision, and additive-grid checks."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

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


def mons(r, D):
    if r == 0:
        yield ()
    else:
        for i in range(D+1):
            for a in mons(r-1, D-i):
                yield (i,)+a


def weight(a, b, t):
    if any(i < j for i, j in zip(a, b)):
        return 0
    return prod(comb(i, j)*x**(i-j) for i, j, x in zip(a, b, t))


def rank(rows, p):
    basis = {}
    for a in rows:
        a = [v % p for v in a]
        for j in sorted(basis):
            if a[j]:
                a = [(u-a[j]*v) % p for u, v in zip(a, basis[j])]
        if any(a):
            j = next(i for i, v in enumerate(a) if v)
            basis[j] = [v*pow(a[j], -1, p) % p for v in a]
    return len(basis)


for r, n, L in ((1, 3, 6), (2, 2, 5), (2, 3, 3), (3, 2, 3)):
    M = r*(n-1)+n*(L-1)
    for e in (n**r-1, n**r):
        grid = list(product(range(n), repeat=r))[:e]
        cols = list(mons(r, M))
        rows = [[weight(a, b, u) for a in cols] for u in grid for b in mons(r, L-1)]
        check(rank(rows, 1009) == e*comb(r+L-1, r))
        if e == n**r:
            drop = [[v for a, v in zip(cols, row) if sum(a)<M] for row in rows]
            kill(rank(drop, 1009) == len(rows))
for r in range(1, 17):
    for s in range(2, 25):
        t = r*s
        check(comb(r+t+s-2, r) < 3*comb(r+t-1, r))
        check(s*(r+t+s) > s)
        for e in (2, 3, 5, 17, 2048, 100003):
            n = 1
            while n**r < e:
                n *= 2
            a = n//2
            while n-a > 1:
                b = (n+a)//2
                if b**r < e:
                    a = b
                else:
                    n = b
            check((n-1)**r < e <= n**r and n**r <= 2**r*e)

# Relative cubic alpha^3=1+i over F=Q(i). Pair ring with i^2=-1.
def mul(a, b):
    x, y = a
    u, v = b
    return (x*u-y*v, x*v+y*u)


def pw(a, n):
    out = (1, 0)
    for _ in range(n):
        out = mul(out, a)
    return out


def sc(c, a):
    return tuple(c*x for x in a)


def add(*vs):
    return tuple(sum(col) for col in zip(*vs))


g = (1, 1)
one = (1, 0)
O = (0, 0)
E1 = (one, O, O)
X = (O, one, O)
Z = (O, O, O)


def emul(a, b):
    c = list(Z)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            k = (i+j) % 3
            c[k] = add(c[k], mul(mul(u, v), pw(g, (i+j)//3)))
    return tuple(c)


def epow(a, n):
    r = E1
    for _ in range(n):
        r = emul(r, a)
    return r


def eadd(*vs):
    return tuple(add(*col) for col in zip(*vs))


def ef(c):
    return (c, O, O)


def hv(P, h, t):
    return eadd(Z, *(emul(ef(sc(comb(i, h), a)), epow(t, i-h))
                     for i, a in P.items() if i >= h))


def convol(A, B):
    C = {}
    for i, u in A.items():
        for j, v in B.items():
            C[i+j] = add(C.get(i+j, O), mul(u, v))
    return C


# Q0(X)=4gX-X^4, P0=3g. Values satisfy Q0'(alpha)=0 and Q0(alpha)=3g alpha.
# Multiply both by X^3-g and differentiate together.
P = convol({0: sc(3, g)}, {3: one, 0: sc(-1, g)})
Q0 = {1: sc(4, g), 4: (-1, 0)}
Q1 = convol(Q0, {3: one, 0: sc(-1, g)})
for h in range(3):
    check(hv(Q1, h, X) == emul(X, hv(P, h, X)))
kill(hv(P, 0, X) != Z)
kill(hv(Q1, 3, X) == emul(X, hv(P, 3, X)))
P1 = {i-1: sc(i, c) for i, c in P.items() if i}
Q2 = {i-1: sc(i, c) for i, c in Q1.items() if i}
check(hv(P1, 0, X) == (O, O, sc(9, g)))
omega = (O, (0, Q(-1, 18)), O)
check(emul(omega, hv(P1, 0, X)) == E1)
kill(hv(Q2, 1, X) == Z)


def fjet(x, y):
    p, pp = [hv(P1, h, x) for h in range(2)]
    a, aa = [hv(Q2, h, x) for h in range(2)]
    sub = lambda a: emul(ef((-1, 0)), a)
    twice = lambda a: eadd(a, a)
    b = eadd(twice(E1), sub(emul(y, p)))
    return (emul(emul(a, y), b),
            eadd(emul(emul(aa, y), b), sub(emul(emul(a, pp), epow(y, 2)))),
            emul(a, eadd(twice(E1), sub(twice(emul(p, y))))))


check(fjet(X, omega) == (X, Z, Z))
for j, k in product(range(6), range(3)):
    point = (eadd(X, ef((j, 0))), eadd(omega, ef((k, 0))))
    for l, h in product(range(6), range(3)):
        hit = fjet(eadd(point[0], ef((-l, 0))), eadd(point[1], ef((-h, 0))))
        if (j, k) == (l, h):
            check(hit == (X, Z, Z))
        else:
            kill(hit == (X, Z, Z))
        at_node = fjet(ef((j-l, 0)), ef((k-h, 0)))
        check(all(v[1:] == (O, O) and all(int(c) == c for c in v[0]) for v in at_node))

for v, s in ((2, 4), (3, 3), (4, 3), (5, 3)):
    slots = list(mons(v, s-1))
    check(len(slots) == comb(v+s-1, v))
    t = tuple(range(v))
    for a in mons(v, s+1):
        for b in slots:
            if any(i<j for i, j in zip(a, b)):
                continue
            for i in range(v):
                for j in range(s-sum(b)):
                    h = tuple(a0+j*(l == i) for l, a0 in enumerate(b))
                    check(h in slots)
                    check(weight(a, h, t)*comb(h[i], j) ==
                          weight(a, b, tuple(x if l!=i else 1 for l,x in enumerate(t)))
                          *comb(a[i]-b[i], j)*t[i]**max(0, a[i]-b[i]-j))
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
