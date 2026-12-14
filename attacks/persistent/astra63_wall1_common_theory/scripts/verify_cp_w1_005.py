"""Thick jet interpolation, differential extraction and price checks."""
from itertools import product
from math import comb, prod, log, ceil
from fractions import Fraction as F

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


def mons(r, bound):
    if r == 0:
        yield ()
    else:
        for i in range(bound + 1):
            for v in mons(r-1, bound-i):
                yield (i,)+v


def rank(rows, p):
    basis = {}
    for row in rows:
        a = [x % p for x in row]
        for k in sorted(basis):
            if a[k]:
                c = a[k]
                a = [(x-c*y) % p for x, y in zip(a, basis[k])]
        if any(a):
            q = next(i for i, x in enumerate(a) if x)
            b = pow(a[q], -1, p)
            basis[q] = [x*b % p for x in a]
    return len(basis)


def grid(r, n, h, degree, p=1009):
    jets = list(mons(r, h-1))
    points = list(product(range(n), repeat=r))
    base = list(mons(r, degree))
    def entry(a, u, v):
        if any(i < j for i, j in zip(u, v)):
            return 0
        return prod(comb(i, j)*x**(i-j) for x, i, j in zip(a, u, v))
    rows = [[entry(a, u, v) for u in base] for a in points for v in jets]
    return len(rows), rank(rows, p)


for r, n, top in [(1, 2, 11), (1, 4, 6), (2, 2, 6), (2, 3, 4), (3, 2, 3)]:
    for h in range(1, top+1):
        M = r*(n-1)+n*(h-1)
        size, got = grid(r, n, h, M)
        check(size == n**r*comb(r+h-1, r) == got)
        kill(grid(r, n, h, M-1)[1] == size)


# Arithmetic in Q(sqrt 2) with numerator pairs.
def mul(p, q):
    a, b = p
    c, d = q
    return (a*c+2*b*d, a*d+b*c)


def plus(p, q):
    return (p[0]+q[0], p[1]+q[1])


def hasse(poly, h):
    out = (0, 0)
    for i, c in poly.items():
        if i >= h:
            k, r = divmod(i-h, 2)
            out = plus(out, mul((c*comb(i, h)*2**k, 0), (1-r, r)))
    return out


P = {2: 4, 0: -8}
Q = {5: -1, 3: 8, 1: -12}
y = (0, 1)
for i in range(3):
    check(hasse(Q, i) == mul(y, hasse(P, i)))
kill(hasse(Q, 3) == mul(y, hasse(P, 3)))
kill(hasse(P, 0) != (0, 0))
check(hasse(P, 1) == (0, 8))
check(hasse(Q, 1) == (16, 0))
W = (0, F(1, 16))
check(mul(hasse(P, 1), W) == (1, 0))
check(mul(hasse(Q, 1), W) == y)
# f = Q' W (2 - P' W) and its two partials.
p0, q0 = hasse(P, 1), hasse(Q, 1)
p1, q1 = mul((2, 0), hasse(P, 2)), mul((2, 0), hasse(Q, 2))
check(mul(q1, W) == mul(y, mul(p1, W)))
check(q0 == mul(y, p0))
kill(mul(q1, W) == (0, 0))
kill(q0 == (0, 0))

for ell in list(range(1, 33))+[64, 128, 256, 1024]:
    for s in (2, 3, 5, 8, 17, 129, 10**6):
        d = 2**ell
        t, L = s*ell, s*(ell+1)-1
        n1, n2 = comb(ell+t-1, ell), comb(ell+L-1, ell)
        check(n1 <= n2 < 3*n1)
        check((s+1)**(s-1) < 3*s**(s-1))
        M = ell+2*(L-1)
        D = s*(M+1)
        check(D <= 5*s*s*ell)
        for delta in (0, 1, 23, 10**6):
            U = log(256*d*d*n2*M)+2*delta
            E = log(d*n2) + M*(U+log(2))
            R = 4*(E+2)
            H = D+3+R+E
            check(U <= 2*delta+12*s*ell)
            check(E <= 80*s*s*ell*ell*(1+delta))
            check(D*H <= 4096*s**4*ell**3*(1+delta))
            check(D*H >= s*(R+E+2))
            kill(D*H <= D*D)
        if ell >= 3:
            kill(n2 <= n1)

for d in range(2, 1100):
    n = max(2, d.bit_length())
    ell = max(1, ceil(log(d)/log(n)))
    while n**ell < d:
        ell += 1
    while ell > 1 and n**(ell-1) >= d:
        ell -= 1
    check(n**ell >= d)
    kill(n**(ell-1) >= d)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill(grid(1, p+1, 1, p, p)[1] == p+1)
    kill(p == 1)
check(comb(32, 5) == 2**5*7*29*31)
kill({2, 7, 29, 31} == {2, 3, 5})

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
