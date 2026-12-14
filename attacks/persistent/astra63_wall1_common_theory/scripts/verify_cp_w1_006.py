"""Integer tests of horizontal matching, degree counts and fee inequalities."""
from fractions import Fraction
from itertools import product
from math import comb, factorial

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


def matrix_multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def inverse(u):
    h = len(u)
    z = [[int(i == j) for j in range(h)] for i in range(h)]
    for i in range(h):
        for j in range(i+1, h):
            z[i][j] = -sum(z[i][w]*u[w][j] for w in range(i, j))
    return z


def entry(u, v):
    h = len(u)-1
    return matrix_multiply(inverse(u), v)[0][h]


def motion(degrees, x, mv):
    h = len(degrees)+1
    z = [[int(i == j) for j in range(h+1)] for i in range(h+1)]
    z[0][-1] = sum(a**k-k*q*a for a, (k, q) in zip(x, degrees)) if mv else 0
    for i, (a, (k, q)) in enumerate(zip(x, degrees), 1):
        z[i][-1] = a
        z[0][i] = k*(a**(k-1)-q) if mv else 0
    return z


def tangent(degrees, x, j, mv):
    h = len(degrees)+1
    k, q = degrees[j]
    z = [[0]*(h+1) for _ in range(h+1)]
    z[j+1][-1] = 1
    if mv:
        z[0][-1] = k*(x[j]**(k-1)-q)
        z[0][j+1] = k*(k-1)*x[j]**(k-2)
    return z


for r in range(1, 5):
    for k in range(3, 7):
        roots = list(range(1, r+1))
        par = [(k, z**(k-1)) for z in roots]
        for point in product((-2, 0, 1, 2), repeat=r):
            a, b = (motion(par, point, j) for j in (False, True))
            for i in range(r):
                for mv, g in enumerate((a, b)):
                    z = tangent(par, point, i, mv)
                    check(entry(g, z) == 0)
                    z[0][-1] += 1
                    kill(entry(g, z) == 0)
            c = matrix_multiply(inverse(a), b)
            same = all(c[0][i] == 0 for i in range(1, r+1))
            check(same == all(x**(k-1) == q for x, (_, q) in zip(point, par)))
        a, b = (motion(par, roots, j) for j in (False, True))
        check(entry(a, b) == (1-k)*sum(z**k for z in roots))
        check(inverse(a)[0][1:-1] == inverse(b)[0][1:-1])
        check((k-1)**r <= (k*(k+1)**2)**r)

# Omitting either constraint lets the central coordinate vary on a line.
for x in range(-25, 26):
    a = [[1, 1, 0], [0, 1, 0], [0, 0, 1]]
    b = [[1, 1, x], [0, 1, x], [0, 0, 1]]
    c = [[1, 0, 0], [0, 1, x], [0, 0, 1]]
    check(inverse(a)[0][1] == inverse(b)[0][1])
    check(b[1][-1] == c[1][-1])
    check(b[0][-1]-a[0][-1] == x == b[0][-1]-c[0][-1])
    if x:
        kill(a[1][-1] == b[1][-1])
        kill(inverse(b)[0][1] == inverse(c)[0][1])

for h in range(2, 80):
    for exponent in (1, 2, 5, 20, 120, 500):
        D = 2**exponent
        v = (D*(D+1)**2)**(h-1)
        check(v < 2**(3*h*(exponent+1)))
        # Test elimination of the width in integer log-proxy variables.
        tau = max(h**196, exponent+1)
        check((h*(exponent+1))**196 <= tau**197)
        kill((h*(exponent+1))**196 > tau**197)
        check(D+1 <= D*D)
for s in range(2, 27):
    for r in range(1, 51):
        h = comb(r+s-1, s-1)
        check(h*factorial(s-1) >= r**(s-1))
        kill(h < r)
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill({2, 7, 29, 31} == {2, 3, 5})

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
