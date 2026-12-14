"""Ramified fifth-power descent in the fifth cyclotomic integers."""
from itertools import product
from math import comb
from sympy import factorint


def red(u):
    r = list(u)+[0]*5
    for i in range(len(r)-1, 3, -1):
        for j in range(1, 5):
            r[i-j] -= r[i]
    return tuple(r[:4])


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(a, n):
    return tuple(x*n for x in a)


def sub(a, b):
    return add(a, scale(b, -1))


def mul(a, b):
    v = [0]*7
    for i in range(4):
        for j in range(4):
            v[i+j] += a[i]*b[j]
    return red(v)


def power(a, n):
    r = ONE
    while n:
        if n % 2:
            r = mul(r, a)
        a = mul(a, a)
        n //= 2
    return r


def conjugate(a, j):
    x = [0]*5
    for k in range(4):
        x[k*j % 5] += a[k]
    return red(x)


def norm(a):
    r = a
    for i in (2, 3, 4):
        r = mul(r, conjugate(a, i))
    if any(r[1:]):
        raise AssertionError(r)
    return r[0]


def ord5(n):
    if n == 0:
        raise ValueError("infinite order")
    v = 0
    while n % 5 == 0:
        v += 1
        n //= 5
    return v


def residue(a):
    return tuple(x % 5 for x in a)


def log5(a):
    # zeta becomes exp(xi) in the truncated polynomial ring.
    r = pow(sum(a), -1, 5)
    x, y, z = [r*sum(c*pow(i, k) for i, c in enumerate(a))*f % 5
               for k, f in ((1, 1), (2, 3), (3, 1))]
    return x, (y-3*x*x) % 5, (z-x*y+2*x**3) % 5


ONE = (1, 0, 0, 0)
ZERO = (0, 0, 0, 0)
Z = (0, 1, 0, 0)
L = sub(ONE, Z)
P = add(add(ONE, Z), power(Z, 4))
ZP = [power(Z, i) for i in range(5)]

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


check(norm(L) == 5 and norm(P) == 1)
check(mul(P, P) == add(P, ONE))
check(residue(power(L, 4)) == ZERO)
check(log5(Z) == (1, 0, 0) and log5(P) == (0, 2, 0))
unit = {residue(mul(power(P, i), ZP[j])): (i, j)
        for i in range(5) for j in range(5)}
check(len(unit) == 25)
for t, (i, j) in unit.items():
    check(log5(t) == (j, (2*i) % 5, 0))
    if (i, j) != (0, 0):
        kill(log5(t) == (0, 0, 0))
for a in product(range(5), repeat=4):
    if not sum(a) % 5:
        continue
    check(residue(power(a, 5)) == residue(scale(ONE, sum(a))))
    for t, (i, j) in unit.items():
        x, y, z = log5(a)
        check(log5(mul(t, a)) == ((x+j) % 5, (y+2*i) % 5, z))
for a in product(range(-3, 4), repeat=4):
    v = list(a)+[0]
    d = sum((v[i]-v[j])**2 for i in range(5) for j in range(i))
    if d == 4:
        check(a in ZP or scale(a, -1) in ZP)
    if a == ZERO:
        continue
    if norm(a) == 1:
        b = conjugate(a, 4)
        check(sum(mul(r, b) == a for r in ZP) == 1)
# All five alignments, including the first possible high depth.
for m in range(2, 9):
    for j in range(5):
        for q in (1, 2, 3, 4, 6, 11):
            X = ONE
            Y = mul(ZP[-j], sub(scale(power(L, 5*m-4), q), ONE))
            A = [add(X, mul(w, Y)) for w in ZP]
            orders = [ord5(norm(a)) for a in A]
            check(orders[j] == 5*m-4 and sum(orders) == 5*m)
            kill(orders.count(1) != 4)
            check(norm(add(power(X, 5), power(Y, 5))) == norm(A[j]) *
                  norm(A[(j+1) % 5])*norm(A[(j+2) % 5]) *
                  norm(A[(j+3) % 5])*norm(A[(j+4) % 5]))
            for i in (1, 2):
                a = A[(j+i) % 5]
                b = A[(j-i) % 5]
                check(add(a, mul(ZP[i], b)) == mul(add(ONE, ZP[i]), A[j]))
                kill(sub(a, mul(ZP[i], b)) == mul(add(ONE, ZP[i]), A[j]))
                check(ord5(norm(sub(a, sub(ONE, ZP[i])))) == 5*m-4)
                check(ord5(norm(mul(add(ONE, ZP[i]), A[j])))-1 == 5*(m-1))
                kill(ord5(norm(A[j]))-1 == 5*m)
                check(norm(add(ONE, ZP[i])) == 1)
# The closest center modulo lambda squared is unique.
for t in product(range(5), repeat=3):
    Y = sub(mul(L, red(t)), ONE)
    if any(Y == scale(w, -1) for w in ZP):
        continue
    h = [ord5(norm(add(ONE, mul(w, Y)))) for w in ZP]
    check(sum(e >= 2 for e in h) == 1)
    kill(sum(h) == 5)
check(factorint(1+624**5) == {5: 5, 11: 1, 2752201591: 1})
a = sub(power(L, 6), ONE)
check([norm(add(ONE, mul(w, a))) for w in ZP] == [5**6, 5755, 2255, 11005, 18755])
# Absolute product bounds without rounded real logarithms. At step k,
# heights raised to four are contracted by (16/5) to the geometric sum.
from fractions import Fraction as Q
for k in range(18):
    g = sum((Q(1, 5**i) for i in range(1, k+1)), Q(0))
    check(g == (1-Q(1, 5**k))/4)
    check(g < Q(1, 4))
    if k:
        kill(g == (1-Q(1, 5**k))/5)
check(5**(10*4) > 16**4*Q(16, 5)**5)
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, k) % p == 0 for k in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
