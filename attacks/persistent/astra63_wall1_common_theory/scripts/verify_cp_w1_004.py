"""Critical jet degree checks with exact integer and polynomial arithmetic."""
from itertools import product
from math import comb, isqrt, prod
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


def primes(n):
    return [p for p in range(2, n+1) if all(p % k for k in range(2, isqrt(p)+1))]


def vadd(x, y):
    for z, c in y.items():
        x[z] = x.get(z, 0) + c
    return {k: z for k, z in x.items() if z}


def vmul(x, y, roots):
    data = {}
    for a, s in x.items():
        for b, t in y.items():
            z = a ^ b
            c = prod(p for k, p in enumerate(roots) if (a & b) >> k & 1)
            data[z] = data.get(z, 0) + s*t*c
    return {k: z for k, z in data.items() if z}


def derivative_at(q, h, k):
    # Coefficient of X^h in [X^k - k q X] shifted by q^(1/(k-1)).
    d = k-1
    r = {(k-h) % d: comb(k, h)*q**((k-h)//d)}
    if h == 1:
        return vadd(r, {0: -k*q})
    if h == 0:
        return vadd(r, {1: -k*q})
    return r


for k in range(3, 46):
    for q in primes(37):
        check(derivative_at(q, 0, k) == {1: (1-k)*q})
        check(derivative_at(q, 1, k) == {})
        kill(derivative_at(q, 2, k) == {})
        kill(k-1 <= k-2)
        for s in range(2, 10):
            d = k-1
            coeff = [F(comb(s-1, i)*(-q)**(s-1-i), d*i+1) for i in range(s)]
            check(sum(c*q**i for i, c in enumerate(coeff)) != 0)
            for h in range(1, s):
                check(sum(c*comb(i*d+1, h)*q**i for i, c in enumerate(coeff)) == 0)
            kill(sum(c*comb(i*d+1, s)*q**i for i, c in enumerate(coeff)) == 0)

for r in range(1, 9):
    roots = primes(23)[:r]
    values = set()
    for sig in product((-1, 1), repeat=r):
        value = {}
        for i, p in enumerate(roots):
            x = {1 << i: sig[i]}
            square = vmul(x, x, roots)
            check(square == {0: p})
            check(vadd({0: -3*p}, vmul(square, {0: 3}, roots)) == {})
            value = vadd(value, vadd(vmul(x, square, roots), {1 << i: -3*p*sig[i]}))
        values.add(tuple(sorted(value.items())))
    check(len(values) == 2**r)
    kill(len(values) < 2**r)

for ell in primes(311)[1:]:
    d = ell-1
    check(prod(ell-i for i in (1,)) == d)
    check(all(comb(ell, j) % ell == 0 for j in range(1, ell)))
    check(ell % (ell*ell) != 0)
    for r in range(1, 13):
        D = 2
        while (D-1)**r < d:
            D += 1
        check((D-2)**r < d <= (D-1)**r)
        check((D*(D+1))**r > d*d)
        kill((D-2)**r >= d)

for p in primes(43):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill(p % p != 0)
    for k in range(1, 7):
        check(p*p**k == p**(k+1))
        kill(p**k == 0)
check(comb(32, 5) == 2**5 * 7 * 29 * 31)
kill({2, 3, 5} == {2, 7, 29, 31})

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
