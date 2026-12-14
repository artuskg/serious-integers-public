#!/usr/bin/env python3
"""A simultaneous ideal construction in Z[sqrt(10)], with oriented split primes."""
import argparse
from math import gcd, prod
from functools import cache
from sympy import integer_nthroot, isprime, primerange, sqrt_mod

P = 7
Q = (1125899906842723, 2251799813685413, 4503599627370517,
     9007199254740997, 18014398509482147, 36028797018964307)
A = prod(Q) ** P
F = (6 * 1727) ** 4 * 2 ** 256
LAM = 1009
C = 1728 ** 2 * 1727 ** 3
SMALL = prod(int(l) for l in primerange(2, 16 * P * P + 1))
FORBID = SMALL * LAM * prod(Q)


def merge(a, b):
    """Intersection of coprime oriented ideals (n, sqrt(10)-r)."""
    n, r = a
    m, s = b
    return n * m, r + n * (((s - r) * pow(n, -1, m)) % m)


def short_basis(n, r):
    u, v = (n, 0), (-r, 1)

    def dot(a, b):
        return a[0] * b[0] + 10 * a[1] * b[1]

    while True:
        if dot(v, v) < dot(u, u):
            u, v = v, u
        d = dot(u, u)
        j = (2 * dot(u, v) + d) // (2 * d)
        if not j:
            return u, v
        v = (v[0] - j * u[0], v[1] - j * u[1])


def order(n, i):
    r = i * n % P
    return (n * n * i * (P - i) - r * (P - r)) // P


def small_rule(n):
    return gcd(n, 2**3 * 3) * (13 if n % 4 == 0 else 1)


def build():
    roots = [int(sqrt_mod(10, q)) for q in Q]
    results = {}
    extra = {}
    forbidden = FORBID
    for n in range(2, P + 1):
        modulus = (1, 0)
        for i, q in enumerate(Q, 1):
            j = order(n, i)
            if j:
                m = q ** j
                r = roots[i - 1]
                for _ in range(j.bit_length()):
                    r = (r - (r * r - 10) * pow(2 * r, -1, m)) % m
                modulus = merge(modulus, (m, r))
        for d, ideal in extra.items():
            if n % d == 0:
                modulus = merge(modulus, ideal)
        norm, root = modulus
        u, v = short_basis(norm, root)
        det = u[0] * v[1] - u[1] * v[0]
        scale = LAM ** (n*n // 2) * F ** (n*n-1)
        twist = LAM if n % 2 == 0 else 1
        target = int(integer_nthroot((C*A) ** (n*n-1) * scale**12 //
                                     (twist**6 * small_rule(n)**12), 12)[0])
        h = target * v[1] // det
        k = -target * u[1] // det
        for j in range(8192):
            i1, i2 = divmod(j, 64)
            x = (h+i1) * u[0] + (k+i2) * v[0]
            y = (h+i1) * u[1] + (k+i2) * v[1]
            t, rem = divmod(x*x - 10*y*y, norm)
            if not rem and t > 1 and gcd(t, y * forbidden) == 1:
                extra[n] = (t, (-x * pow(y, -1, t)) % t)
                forbidden *= t
                results[n] = (x, y, t)
                break
        else:
            raise RuntimeError(("no avoiding point", n))
    return results


@cache
def root_at(q, j):
    root = int(sqrt_mod(10, q))
    lifted = int(sqrt_mod(10, q ** (j + 1)))
    return lifted if lifted % q == root else -lifted


def audit(data, only=None):
    for n, (x, y, t) in data.items():
        if only is not None and n != only:
            continue
        # Check orientation by evaluating directly at a new Hensel root.
        fixed = 1
        for i, q in enumerate(Q, 1):
            j = order(n, i)
            lifted = root_at(q, j)
            if (x + lifted * y) % q**j or (x + lifted * y) % q**(j+1) == 0:
                return "pole"
            fixed *= q**j
        quotient, remainder = divmod(x*x - 10*y*y, fixed)
        if remainder or quotient != prod(data[d][2] for d in data if n % d == 0):
            return "primitive"
        if gcd(t, FORBID * prod(data[d][2] for d in data if d < n)) != 1:
            return "support"
        # Enclose BOTH embeddings without evaluating a floating-point root.
        denom = (LAM * F**2) ** (n*n-1)
        center = (C*A) ** (n*n-1) * denom**6
        for sign in (-1, 1):
            a = (x + sign * 4 * abs(y)) * small_rule(n)
            if a <= 0 or abs(a**12 - center) * 2**40 > center:
                return "box"
    return "ok"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if not all(isprime(q) and 2**(49+i) < q < 2**(50+i) and
               q % 5 in (2, 3) for i, q in enumerate(Q, 1)):
        raise ValueError("nonprincipal windows")
    data = build()
    verdict = audit(data)
    if verdict != "ok":
        raise ValueError(verdict)
    if args.self_test:
        x, y, t = data[6]
        for change, why in [((x, -y, t), "pole"), ((x, y, t*data[2][2]), "primitive"),
                            ((-x, -y, t), "box")]:
            if audit({**data, 6: change}, only=6) != why:
                raise ValueError(why)
    print("Oriented nonprincipal ideals, proper divisor factors and both real boxes passed.")


if __name__ == "__main__":
    main()
