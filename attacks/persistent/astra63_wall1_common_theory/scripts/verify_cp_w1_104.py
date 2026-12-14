"""Digit homogeneous basis determinant, resultants and local cost."""
from math import factorial, comb, prod, gcd, log
from random import Random
from fractions import Fraction as Q
from sympy import symbols, resultant, factorint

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


def mul(x, y, prime):
    z = [0]*(len(x)+len(y)-1)
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            z[i+j] += u*v
    return [n % prime for n in z]


def powers(x, n, prime):
    out = [[1]]
    for _ in range(n):
        out.append(mul(out[-1], x, prime))
    return out


def sub(f, A, B, p):
    return [sum(u*z for u, z in zip(f, t)) % p
            for t in zip(*(mul(A[i], B[len(f)-1-i], p)
                            for i in range(len(f))))]


def digitrows(f, g, k, p):
    d = len(f)-1
    rows = [[1]]
    a, b = [0, 1], [1, 0]
    for _ in range(k):
        A, B = powers(a, d, p), powers(b, d, p)
        block = [mul(A[i], B[d-1-i], p) for i in range(d)]
        rows = [mul(u, v, p) for v in block for u in rows]
        a, b = sub(f, A, B, p), sub(g, A, B, p)
    return rows


def det(rows, p):
    a = [row[:] for row in rows]
    n = len(a)
    ans = 1
    for j in range(n):
        k = next((l for l in range(j, n) if a[l][j] % p), None)
        if k is None:
            return 0
        if k != j:
            a[j], a[k] = a[k], a[j]
            ans = -ans
        ans = ans*a[j][j] % p
        inv = pow(a[j][j], -1, p)
        for i in range(j+1, n):
            c = a[i][j]*inv % p
            for l in range(j+1, n):
                a[i][l] = (a[i][l]-c*a[j][l]) % p
    return ans


def syl(f, g, p):
    n = len(f)-1
    return det([[0]*j+h+[0]*(n-1-j) for h in (f, g) for j in range(n)], p)


def frey(a, b):
    return [a*a*b*b, 0, 2*a*b, 0, 1], [0, -4*a*b, 4*(b-a), 4, 0]

rng = Random(104902)
x, a, b = symbols("x a b")
res = resultant((x*x+a*b)**2, 4*x*(x-a)*(x+b), x)
check((res-256*(a*b*(a+b))**4).expand() == 0)
kill((res-16*(a*b*(a+b))**2).expand() == 0)
tests = 0
evaluations = 0
for p in (1009, 10007, 1000003):
    for d, k in ((2, 2), (2, 3), (2, 5), (3, 2), (3, 3),
                 (4, 2), (4, 3), (5, 2), (6, 2)):
        M = d**k
        E = Q(M, 2*d)*(Q(M-1, d-1)-k)
        check(E.denominator == 1)
        E = int(E)
        for sample in range(6):
            f, g = [[rng.randrange(p) for _ in range(d+1)] for _ in range(2)]
            if sample == 0:
                f[0] = g[0] = 0
            if sample == 1:
                f[-1] = 0
            if d == 4 and sample >= 3:
                a, b = rng.randint(2, 100), rng.randint(1, 100)
                f, g = frey(a, b)
            R = syl(f, g, p)
            if d == 4 and sample >= 3:
                check(R**2 % p == pow(256*(a*b*(a+b))**4, 2, p))
            rows = digitrows(f, g, k, p)
            check(len(rows) == M and all(len(t) == M for t in rows))
            D = det(rows, p)
            check(D*D % p == pow(R, 2*E, p))
            wrong = pow(R, M*(M-1)//(d*(d-1)), p)
            if wrong != pow(R, 2*E, p):
                kill(D*D % p == wrong)
            if sample == 2:
                nodes = rng.sample(range(1, p), M)
                vals = [[sum(c*pow(z, j, p) for j, c in enumerate(r)) % p
                         for z in nodes] for r in rows]
                V = prod(z-y for i, z in enumerate(nodes) for y in nodes[:i])
                check(det(vals, p) == D*V % p)
                evaluations += 1
            tests += 1
print(f"{tests} digit basis determinants, {evaluations} Vandermonde evaluations")
for d in range(2, 24):
    e = 0
    for k in range(1, 28):
        L = d**(k-1)
        M = L*d
        e = d*e+L*(L-1)//2
        check(Q(2*e, M*(M-1)) == Q(1, d*(d-1))-Q(k, d*(M-1)))
        kill(Q(2*e, M*(M-1)) == Q(1, d*(d-1)))
for a in range(1, 100):
    for b in range(1, a+1):
        if gcd(a, b) != 1:
            continue
        B = a*b*(a+b)
        f, g = frey(a, b)
        check(max(map(abs, f+g)) <= 4*B*B)
        check(256*B**4 <= B**12)
        check(factorial(8)*(4*B*B)**7 <= B**45)
check(4+6*(15+4)+6 <= 128)
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
