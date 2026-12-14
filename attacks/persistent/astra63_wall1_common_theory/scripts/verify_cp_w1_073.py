"""Diagonal price, relative Jacobian normalization and restricted cubic degree bounds."""
from fractions import Fraction as Q
from itertools import product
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


# One column coefficient per fixed width must serve every tuple type.
rng = Random(730038)
for n in (2, 3, 10, 30, 72):
    C = [[1+rng.randrange(10**10) for r in range(n)] for j in range(n)]
    C[-1][0] = 10**25
    a = [max([1]+[C[j][r] for j in range(r+1)]) for r in range(n)]
    b = [max([1]+C[j][:j]) for j in range(n)]
    kill(C[-1][0] <= a[0])
    for j in range(n):
        prices = [rng.randrange(1, 10**12) for _ in range(n)]
        check(all(C[j][r] <= b[j]*a[r] for r in range(n)))
        check(min(C[j][r]*prices[r] for r in range(n)) <=
              b[j]*min(a[r]*prices[r] for r in range(n)))

# Absolute normalization of a local term and inertial correction.
for p, f, e, d, tag in product((2, 3, 5, 7), range(1, 7), range(1, 11),
                               (1, 2, 10), (0, 1)):
    # In units of log p. Use one lower prime of residue degree d.
    step = Q(1, e)
    weight = Q(e*f*d, e*f*d)
    check(weight*step == Q(f*d, e*f*d))
    upper = Q(tag*f*d, e*f*d)
    base = Q(tag*d, d)
    T = Q((e-1)*f*d, e*f*d)
    check(base-upper == tag*T)
    if tag and e > 1:
        kill(base-upper == 0)
    if f != 1:
        kill(weight*step == Q(d, e*f*d))
    if p == 2 and e % 2 == 0:
        check(T < 1)
        kill(T == Q(e, e))
for a0, f0, e, g in product(range(1, 15), range(1, 6), range(1, 9), (1, 2, 5)):
    d = a0*f0*e*g
    tabs = Q((a0*e-1)*f0*g, d)
    tbase = Q((a0-1)*f0, a0*f0)
    trel = Q((e-1)*f0*g, d)
    check(tabs == tbase+trel)
    kill(tabs == tbase+trel+Q(1, d))
# Proper-open contradiction with arbitrary negative lower height bound.
for H0, C, i, w, eps in product((0, 1, 17, 1000), (0, 3, 10**5),
                               (1, 3, 11, 10**8), (1, 32, 1000),
                               (Q(1, 100), Q(1), Q(10))):
    h = H0-C
    H = H0+i*w
    eta = min(Q(1), eps)/3
    check(Q(w, H) <= Q(1, i))
    check(eps*h+i*w >= 3*eta*H-eps*C)
    if 2*eta*H > eps*C:
        check(eps*h+i*w > eta*H)
    if C:
        kill(eps*h+i*w >= eps*H0+i*w)

# Cubic logarithm and the optional square in the discriminant dominated range.
for L, delta, M in product((1, 2, 3, 36, 321, 10**5), (0, 1, 15, 1800, 10**6),
                           (1, 4, 7, 100)):
    X = M*L
    s = M*L
    u = M*(L+delta)
    price = (X+s)**2*(X+u)
    check(price <= 8*M**3*L**2*(L+delta))
    check(price <= 8*M**3*L**3*(1+delta))
    if delta >= L:
        check(price <= 12*M**3*L**2*(1+delta))
    if delta == 0 and L > 2:
        kill(price <= 12*M**3*L**2)
    # An arbitrary degree polynomial cap on each ordinary step gives
    # a fourth power using a larger interpolation width.
    for r in (1, 2, 5, 17):
        y = M*X**r
        lo, hi = 0, 1 << ((y.bit_length()+2*r-1)//(2*r))
        while hi-lo > 1:
            mid = (lo+hi)//2
            if mid**(2*r) < y:
                lo = mid
            else:
                hi = mid
        check(lo**(2*r) < y <= hi**(2*r))
        check(hi**2 <= 4*M*X)
        U = 2*X*hi
        check(U**2 <= 16*M*X**3)
        check((X+U)**2*(X+u) <= 50*M**5*L**4*(1+delta))
        if X > 100 and M == 1:
            kill(U <= 10*X)

for h in range(1, 12):
    n = 3*7**(h-1)
    check(n >= 3)
    # log(F degree) <= n, ell <= 2n, delta <= 11n, orbit height <= 16.
    check((2*n)**2*(2*n+11*n+16) <= 80*n**3)
    check(2610**2 < 2**23 and 10440 < 2**14)
    if n > 80:
        kill(n**4 <= 80*n**3)
    for r in (1, 2, 3, 13):
        if n > 2*r*(5*n.bit_length()):
            # d^(1/(2r)) > n^5, evaluated without constructing d.
            check(n > 10*r*n.bit_length())
            kill(n <= 8*r*n.bit_length())
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p**5 <= 3)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
