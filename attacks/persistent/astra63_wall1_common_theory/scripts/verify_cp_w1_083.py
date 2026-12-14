"""Exact arithmetic, group and quintic tests for minimum-height order-five signs."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod, comb
from sympy import Poly, symbols, expand, cancel, factorint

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


x, A, B, c, m, t = symbols("x A B c m t")
f = x**4-2*A*x*x-8*B*x+A*A
g = 4*(x**3+A*x+B)
r = Poly(f-(m-x)*g, x).rem(Poly(x*x-m*x+c, x)).as_expr()
check(expand(r-((m**3-6*c*m-2*m*A-4*B)*x+5*c*c-c*m*m-2*c*A-4*m*B+A*A)) == 0)
kill(expand(r-((m**3+6*c*m-2*m*A-4*B)*x+5*c*c-c*m*m-2*c*A-4*m*B+A*A)) == 0)
c = (t*t-2)/(4*t*t+1)
a = c-1+t*(1-4*c)
b = (1-6*c-2*a)/4
z = 4*t-11
check(cancel(a*a+2*(1-c)*a-1+5*c+5*c*c) == 0)
check(cancel(1728*4*a**3/(4*a**3+27*b*b)-(z*z+10*z+5)**3/z) == 0)
kill(cancel(1728*4*a**3/(4*a**3+27*b*b)-(z*z+5*z+5)**3/z) == 0)
for w in range(-9, 0):
    check(abs(w*w+10*w+5) >= 4)
    kill(abs(w) >= abs(w*w+10*w+5)**3)
for j in range(-100, 101):
    for k in range(1, 40):
        if gcd(j, k) == 1:
            check(gcd(j*j+10*j*k+5*k*k, k) == 1)

# Exceptional empty support, with a lifted point of order five at 41.
p = 41
g = Poly(x**5-18*x**4+2*x**3-6*x*x+4*x-20, x, modulus=p)
q = Poly(x, x, modulus=p)
v = q
for i in range(1, 6):
    v = (v**p).rem(g)
    check((v == q) == (i == 5))
check(g.is_irreducible)


def dup(X, Z):
    return X**4-30*X*X*Z*Z-72*X*Z**3+225*Z**4, 4*Z*(X**3+15*X*Z*Z+9*Z**3)


y, w = dup(x, 1)
Y, W = dup(y, w)
F = Poly(Y-x*W, x, modulus=41)
check(F.rem(g).is_zero)
kill(F.diff().rem(g).is_zero)
kill(Poly(w, x, modulus=41).rem(g).is_zero)
kill(Poly(y-x*w, x, modulus=41).rem(g).is_zero)
kill(Poly(W, x, modulus=41).rem(g).is_zero)
check((3*1727 % p, 2*1727**2 % p) == (15, 9))

# Generate the group with two transvections and classify the projective orbits.
one = (1, 0, 0, 1)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e+b*g) % 5, (a*f+b*h) % 5,
            (c*e+d*g) % 5, (c*f+d*h) % 5)


def canon(x):
    return min(x, tuple(-a % 5 for a in x))


def det(x):
    return (x[0]*x[3]-x[1]*x[2]) % 5


def inv(x):
    a, b, c, d = x
    return tuple(v*pow(det(x), -1, 5) % 5 for v in (d, -b, -c, a))


GL = [x for x in product(range(5), repeat=4) if det(x)]
SL = {x for x in GL if det(x) == 1}
PSL = {canon(x) for x in SL}
check((len(GL), len(SL), len(PSL)) == (480, 120, 60))
for i in range(1, 5):
    for j in range(1, 5):
        gen = [(1, i, 0, 1), (1, 0, j, 1)]
        S = {one}
        while True:
            S1 = S | {mul(x, y) for x in S for y in gen}
            if S1 == S:
                break
            S = S1
        check(S == SL)
invol = {x for x in PSL if x != one and canon(mul(x, x)) == one}
check(len(invol) == 15)
V = {frozenset(y for y in PSL if canon(mul(x, y)) == canon(mul(y, x)))
     for x in invol}
check(len(V) == 5 and all(len(U) == 4 for U in V))
action = set()
for g in PSL:
    action.add(tuple(frozenset(canon(mul(mul(g, x), inv(g))) for x in U)
                     for U in V))
check(len(action) == 60)
for g in GL:
    for e in range(1, 5):
        v = mul(mul(g, (1, e, 0, 1)), inv(g))
        if v[2] == 0:
            check(pow(v[1], 2, 5) == pow(e*det(g), 2, 5))
            if pow(det(g), 2, 5) != 1:
                kill(pow(v[1], 2, 5) == pow(e, 2, 5))

# Every depth choice on a finite alphabet, including 2 and 3.
P = [2, 3, 7, 11, 13]
for orders in product(range(5), repeat=len(P)):
    B = prod(p**e for p, e in zip(P, orders))
    d = 1728*B-1
    A, C = 3*d, 2*d*d
    delta = -16*(4*A**3+27*C*C)
    check(delta == -1728**2*B*d**3)
    check(Q((-48*A)**3, delta) == Q(1, B))
    check(gcd(B, d) == 1)
    V = {p: e for p, e in zip(P, orders) if e}
    check(factorint(B) == V)
    weight = {p: min(e, 5-e) for p, e in V.items()}
    price = prod(p**e for p, e in weight.items())
    check(B % price == 0)
    for p, e in V.items():
        w = min(k for k in range(1, 30) if k*k % 5 == e*e % 5)
        check(w == weight[p])
        if w > 1:
            kill(pow(1, 2, 5) == pow(e, 2, 5))
        if p >= 7:
            N = 6*B
            mod = p**(2*e)
            defect = ((N**p+1-(N+1)**p)//p) % mod
            theta = (defect-pow(defect, p, mod))//p
            check((theta+N//p) % (mod//p) == 0)
            check(theta % p**(e-1) == 0 and theta % p**e != 0)
            kill((theta-N//p) % (mod//p) == 0)
    if 2 in weight.values():
        kill(price == prod(V))
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(2*7*29*31 == 2*3*5)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
