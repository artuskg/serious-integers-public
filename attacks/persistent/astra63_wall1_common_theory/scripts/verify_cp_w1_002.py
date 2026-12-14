"""Integral translation contents and boundary valuation tests."""
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, prod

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


def order(z, q):
    if z == 0:
        raise ValueError("zero valuation argument")
    if isinstance(z, Fraction):
        return order(z.numerator, q) - order(z.denominator, q)
    k = 0
    while z % q == 0:
        z //= q
        k += 1
    return k


def primes(n):
    result = []
    i = 2
    while i*i <= n:
        if n % i == 0:
            result.append(i)
            while n % i == 0:
                n //= i
        i += 1
    if n > 1:
        result.append(n)
    return result


def trace_ring(m, b, n):
    t = [3, 0, 2*b]
    for r in range(3, m + 1):
        t.append(b * t[-2] - n * t[-3])
    return -t[m]


def expansion(m, b, n):
    s = (m-3)//2
    return sum(Fraction(m*comb(s-j, 2*j), 2*j+1) * b**(s-3*j) * n**(2*j)
               for j in range(s//3+1))


def integral_column(r, u, v):
    def term(indices, z):
        return prod(z + r//2 - i for i in indices)
    return gcd(*(term(sub, u) - term(sub, v)
                 for k in range(1, r+1) for sub in combinations(range(r), k)))


for a in range(1, 49):
    for b in range(1, 49):
        if gcd(a, b) != 1:
            continue
        c = a + b
        B, N = a*a + a*b + b*b, a*b*c
        pr = primes(N)
        check(gcd(B, N) == 1 and 2 in pr)
        for m in (3, 5, 7, 9, 11, 15, 21, 25, 27, 35, 45, 105, 315):
            s = (m-3)//2
            u, v = c**m, a**m+b**m
            g, rem = divmod(u-v, N)
            check(rem == 0 and trace_ring(m, B, N) == u-v)
            check(expansion(m, B, N) == g)
            h = Fraction(g, m*B**s)
            check(1 <= h <= Fraction(4, 3)**s)
            check((h == 1) == (m < 9))
            for q in pr:
                check(order(g, q) == order(m, q))
                if m >= 9:
                    check(order(h-1, q) >= 2*order(N, q)-(q == 3))
                    if m == 9:
                        check(order(h-1, q) == 2*order(N, q)-(q == 3))
            for r in (1, 2, 5):
                check(gcd(N**r, g) == gcd(N**r, m))
            if m in (3, 5, 7, 15, 35, 105):
                check(gcd(N, 2*g) == prod(q for q in pr if (2*m) % q == 0))
                kill(gcd(N, g) == prod(q for q in pr if (2*m) % q == 0))
            if a <= 6 and b <= 6 and m <= 21:
                for r in range(1, 7):
                    check(integral_column(r, u, v) == N*g)
                    kill(integral_column(r, u, v) == g)
            if m == 9 and N % 3 == 0:
                kill(order(h-1, 3) >= 2*order(N, 3))
            if m == 9 and N % 9 == 0:
                kill(gcd(N, 2*g) == 6)

for p in (2, 3, 5, 7, 11, 13):
    for k in range(1, 5):
        terms = {j*p**k: comb(p, j) % p for j in range(1, p)}
        check(not any(terms.values()))
        kill(any(terms.values()))

a, b, c = 5, 27, 32
N = a*b*c
check(comb(c, a) == 2**5 * 7 * 29 * 31)
check(gcd(N, 2*((c**15-a**15-b**15)//N)) == 30)
kill(gcd(N, comb(c, a)) == 30)
kill(gcd(N, 2*((c**3-a**3-b**3)//N)) == 30)
kill(gcd(2*2*4, (4**5-2**5-2**5)//(2*2*4)) == gcd(16, 5))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
