"""Fifth-power defects on exact rational elliptic multiples."""
from fractions import Fraction as F
from math import gcd, isqrt


def add(P, Q):
    if P is None or Q is None:
        return Q if P is None else P
    x, y = P
    u, v = Q
    if u == x and v == -y-4*x-3:
        return None
    slope = ((3*x*x+6*x-4*y)/(2*y+4*x+3)
             if P == Q else (y-v)/(x-u))
    z = slope**2+4*slope-3-x-u
    return (z, slope*(x-z)-y-4*z-3)


def mult(m, P):
    acc = None
    while m:
        if m % 2:
            acc = add(acc, P)
        m //= 2
        if m:
            P = add(P, P)
    return acc


def residue(z, M):
    return z.numerator * pow(z.denominator, -1, M) % M


def log5(z, digits):
    M = 5**digits
    w = (pow(z, 4, M)-1) % M
    assert w % 5 == 0
    out = 0
    for k in range(1, 2*digits+1):
        out += residue(F((-1)**(k+1)*w**k, 4*k), M)
    return out % M


def triples(P, j, ds=0, extra=0):
    x, y = P
    A = x.numerator
    a = x.denominator
    d = isqrt(a)
    assert d*d == a and (y*d**3).denominator == 1
    C = 25+ds-F(28, 12)
    m = 5**(j+1)
    u = 64+residue(-C-F(1, 2)-64, m)+extra*m
    b = A+u*a
    c = a+b
    U = a*a+b*c
    scaled = (-log5(U, 3*j+3)*pow(4, -1, 5**(3*j+3))) % 5**(3*j+3)
    return A, d, a, b, c, u, U, scaled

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


def valuation(n):
    assert n != 0
    k = 0
    while n % 5 == 0:
        n //= 5
        k += 1
    return k


def support(n):
    q, out = 2, set()
    while q*q <= n:
        if n % q == 0:
            out.add(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        out.add(n)
    return out


P = mult(10, (F(-6), F(12)))
previous = None
for j in range(3):
    x, y = P
    check(y*y+4*x*y+3*y == x**3+3*x*x)
    for extra in (0, 1, 4):
        A, d, a, b, c, u, U, scaled = triples(P, j, extra=extra)
        M = max(abs(A), a)
        check(a > 0 and b > 0 and a+b == c and gcd(a, b) == 1)
        check(valuation(d) == j+2)
        check(valuation((-x/y).numerator) == valuation(d))
        check(gcd(U, a*b*c) == 1)
        check(5*a*b*c*U == c**5-a**5-b**5)
        check(M*M <= U*(1+u)**2 and U <= 3*(1+u)**2*M*M)
        check(U == a*a+b*c and gcd(a*a, b*c) == 1)
        check(scaled % 5**(2*j+1) == 0)
        h = scaled // 5**(2*j+1)
        check(h == (15, 90, 215)[j])
        check(h % 125 == 90 or j == 0)
        if j > 0:
            check(h % 5**(j+1) == previous)
        if j == 0:
            check(h % 5 == -(U**4-1)//5 % 5)
        kill(gcd(U, a*b*c) == U)
        kill(c**5-a**5-b**5 == a*b*c*U)
        kill(h == (-h) % 5**(j+2))
        kill(h == (4*h) % 5**(j+2))
        if j == 2:
            mutated = triples(P, j, ds=1, extra=extra)[-1] // 5**(2*j+1)
            check(mutated == 465)
            kill(mutated == h)
    previous = h
    if j < 2:
        P = mult(5, P)

for a in range(1, 65):
    for b in range(1, 65):
        if gcd(a, b) > 1:
            continue
        c = a+b
        U = a*a+b*c
        check(c**5-a**5-b**5 == 5*a*b*c*U)
        check(gcd(U, a*b*c) == 1)
        check(all(q == 3 or q % 3 == 1 for q in support(U)))
        check(U % 9 != 0)
        check(support(a*a*b*c*U) == support(a*b*c) | support(U))
        kill(U == a*a + b*b)
        kill(5*a*b*c*U == a**5+b**5-c**5)

for j in range(1, 9):
    terms = {i*5**j: (1, 5, 10, 10, 5, 1)[i] % 5 for i in range(1, 5)}
    check(not any(terms.values()))
    kill(any(terms.values()))
check(support(5*27*32) == {2, 3, 5})
check(support(889) == {7, 127})
kill(support(889) == {2, 7, 29, 31})

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
