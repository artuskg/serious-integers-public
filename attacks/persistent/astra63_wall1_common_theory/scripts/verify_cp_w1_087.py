"""Local logarithmic obstruction, whole prime support and unramified norm descent."""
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


from collections import Counter
from fractions import Fraction as Q


def quotient(u, v):
    return tuple((x-y) % 5 for x, y in zip(log5(u), log5(v)))


# Exhaust all pairs of units in the 625-element truncated ring, using
# the ratio Y/X and a free choice of the third coordinate of log(X).
R = [a for a in product(range(5), repeat=4) if sum(a) % 5]
check(len(R) == 500)
Xlist = [next(a for a in R if log5(a) == (0, 0, k)) for k in range(5)]
counts = Counter()
for W in R:
    u = sum(W) % 5
    if u == 4:
        continue
    a, b, c = log5(W)
    f = u*pow(1+u, -1, 5) % 5
    g = u*pow(1+u, -2, 5) % 5
    h = u*(1-u)*pow(1+u, -3, 5) % 5
    for X in Xlist:
        Y = mul(W, X)
        A = [add(X, mul(z, Y)) for z in ZP]
        actual = [log5(v)[2] for v in A]
        expect = [(log5(X)[2]+f*c+g*b*(a+i)+h*(a+i)**3) % 5 for i in range(5)]
        check(actual == expect)
        s = sum(bool(t) for t in actual)
        counts[s] += 1
        kill(s == 1)
        if u != 1:
            check(s >= 2)
            kill(expect == [(log5(X)[2]+f*c+g*b*(a+i)) % 5 for i in range(5)])
        elif b != 0:
            check(s == 4)
        if s == 0:
            check(u == 1 and b == 0)
            for i in (1, 2, 3, 4):
                v = quotient(A[(i-a) % 5], A[-a % 5])
                check(v == log5(add(ONE, ZP[i])))
                if a != 0:
                    kill(quotient(A[i], A[0]) == log5(add(ONE, ZP[i])))
check(set(counts) == {0, 2, 3, 4, 5})
for r in range(5):
    for e in range(5):
        if r == e:
            continue
        check(any((r+i) % 5 != e and (r-i) % 5 != e for i in (1, 2)))
W = {pow(k, 5, 25) for k in range(25) if k % 5}
check(W == {1, 7, 18, 24})
for x, y in product(W, repeat=2):
    kill((x+y) % 25 in W)

# A nontrivial pair with precisely two prime ideals over eleven, and
# sharpness of the same-rational-prime caveat above thirty-one.
for Y, N, detect in [(red([-1, -1, -1]), [1, 11, 11, 1, 1], [0, 4, 1, 0, 0]),
                     (scale(ONE, -2), [1, 31, 31, 31, 31], [0, 1, 3, 2, 4]),
                     (ONE, [16, 1, 1, 1, 1], [0, 0, 0, 0, 0])]:
    A = [add(ONE, mul(z, Y)) for z in ZP]
    check([norm(v) for v in A] == N)
    check([log5(v)[2] for v in A] == detect)
    check(norm(add(ONE, power(Y, 5))) == N[0]*N[1]*N[2]*N[3]*N[4])
    for i in (1, 2):
        check(add(A[i], mul(ZP[i], A[-i])) == mul(add(ONE, ZP[i]), A[0]))
        check(sub(A[i], mul(ZP[i], A[-i])) == mul(sub(ONE, ZP[i]), sub(ONE, Y)))
# All nonzero signed-unit fifth powers in a finite exponent window.
U = []
for k in range(-14, 15):
    e = power(P if k >= 0 else sub(P, ONE), abs(5*k))
    U.extend((e, scale(e, -1)))
seen = {}
for i, x in enumerate(U):
    for j, y in enumerate(U[i:], i):
        w = add(x, y)
        if w == ZERO:
            continue
        kill(w in seen)
        seen[w] = (i, j)
check(power(P, 5) == add(scale(P, 5), scale(ONE, 3)))
check(5*Q(3, 2)+3 > 4)

# Actual local and height identities before taking any fifth root.
for x, y in product(range(-8, 9), repeat=2):
    if x == 0 or y == 0 or (x+y)*x*y % 5 == 0:
        continue
    X, Y = scale(ONE, x), scale(ONE, y)
    A = [add(X, mul(w, Y)) for w in ZP]
    for i in (1, 2):
        V = add(ONE, ZP[i])
        Vinv = mul(mul(conjugate(V, 2), conjugate(V, 3)), conjugate(V, 4))
        B = mul(A[i], Vinv)
        D = mul(mul(A[-i], ZP[i]), Vinv)
        check(add(B, D) == A[0])
        check((B == D) == (x == y))
        check(norm(B) == norm(A[i]) and norm(D) == norm(A[-i]))
        kill(norm(B) > 16*max(abs(x), abs(y))**4)
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
