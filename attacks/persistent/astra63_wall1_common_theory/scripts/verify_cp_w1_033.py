"""Conjugate increments, short paths, missing nodes and exact mutations."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from sympy import Matrix, Poly, diff, expand, eye, sqrt, symbols, zeros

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


x, u, z, k = symbols("x u z k")


def group_inverse(a):
    h = a - eye(a.rows)
    b = eye(a.rows)
    for _ in range(a.rows - 1):
        b = (eye(a.rows) - h * b).applyfunc(expand)
    check((a * b - eye(a.rows)).applyfunc(expand) == zeros(a.rows))
    return b


def indirect(p):
    d = p.rows - 1
    for size in range(1, d):
        for subset in combinations(range(1, d), size):
            route = (0,) + subset + (d,)
            v = 1
            for i, j in zip(route, route[1:]):
                v *= p[i, j]
            if expand(v) != 0:
                yield route, expand(v)


def inspect(a, variables, shifts):
    d = a.rows - 1
    inv = group_inverse(a)
    for t in variables:
        check(expand((inv * a.diff(t))[0, d]) == 0)
    sub = {v: v + b for v, b in zip(variables, shifts)}
    p = (inv * a.subs(sub, simultaneous=True)).applyfunc(expand)
    degs = [max(Poly(e, v).degree() for e in a) for v in variables]
    for i in range(d):
        for j in range(i + 1, d + 1):
            for v, bound in zip(variables, degs):
                check(Poly(p[i, j], v).degree() <= (j-i)*bound)
    for route, f in indirect(p):
        for v, bound in zip(variables, degs):
            check(Poly(f, v).degree() <= d*bound)
    return p


# A genuine successful irrational node with variable rational references.
r = sqrt(2)
a = Matrix([[1, 3*x**2, x**3], [0, 1, x], [0, 0, 1]])
p = inspect(a, [x], [-2*r])
for j in range(-30, 31):
    ref = Matrix([[1, 6+3*j*j, 0], [0, 1, j], [0, 0, 1]])
    h = (group_inverse(ref)*a.subs(x, j+r)).applyfunc(expand)
    delta = p.subs(x, j+r).applyfunc(expand)
    conjugate = h.subs(r, -r)
    check((group_inverse(h)*conjugate-delta).applyfunc(expand) == zeros(3))
    check(bool(list(indirect(h))) == (j != 0))
    check((delta[0, 2] == 8*r) == (j == 0))
    if j == 0:
        check(h[0, 2] == -4*r)
        kill(h[1, 2] == 0)

# A constant conjugate centre can have a nonzero indirect path.
for d in range(2, 8):
    n = zeros(d+1)
    for i in range(d):
        n[i, i+1] = i+1
    t = x*x+u
    a = eye(d+1)
    for v in range(1, d+1):
        a += (n*t)**v / factorial(v)
    p = inspect(a, [x, u], [0, z])
    check(p[0, d] == z**d)
    check(len(list(indirect(p))) == 2**(d-1)-1)
    check(expand(diff((p.subs(z, k*z))[0, d], k).subs(k, 0)) == 0)
    for m in range(2, 8):
        check(expand((p**m)[0, d] - (m*z)**d) == 0)
        kill(expand((p**m)[0, d] - m*z**d) == 0)
    if d % 2:
        check(p[0,d].subs(z,-2*r) == -2*(2**(d-1))*r**d)

# Dropping the path condition makes every node successful.
a = Matrix([[1, 2*x, x**2], [0, 1, x], [0, 0, 1]])
inspect(a, [x], [-2*r])
for j in range(150):
    ref = Matrix([[1, 2*j-1, 2-j*j+j], [0, 1, 0], [0, 0, 1]])
    h = (group_inverse(ref) * a.subs(x, j+r)).applyfunc(expand)
    check(h[0, 2] == r)
    kill(not list(indirect(h)))

# Exact rectangular zero counts, also for coefficient recovery from good nodes.
for m, l in product(range(4, 12), range(3, 12)):
    for i, j in product(range(1, m), range(1, l)):
        count = sum(a < i or b < j for a in range(m) for b in range(l))
        check(count == m*l-(m-i)*(l-j))
        check(F(count, m*l) <= F(i, m)+F(j, l))
        if i+j < min(m,l):
            kill(F(count, m*l) <= max(F(i,m), F(j,l)))
# The coefficient descent at the threshold can fail sharply.
for n in range(1, 20):
    zset = set(range(n))
    values = []
    for j in range(3*n):
        a = 1
        for b in zset:
            a *= j-b
        values.append((r*a).is_rational)
    check(sum(values) == n)
    kill(all(values))

# Frobenius on the quadratic-shift example in positive characteristic.
for p0 in (3, 5, 7, 11, 13, 17, 19):
    check(all(comb(p0, i) % p0 == 0 for i in range(1, p0)))
    for exponent in range(1, 5):
        check((p0**exponent) % (2*p0**exponent) != 0)
        kill((p0**exponent) % p0 != 0)
check(comb(32,5) == 2**5*7*29*31)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
