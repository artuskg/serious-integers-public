#!/usr/bin/env python3
"""Ordinary alternating covers in degrees eight and nine. Exact real and finite places."""
from math import gcd, prod
from sys import argv

from sympy import Matrix, Poly, QQ, isprime, primerange, symbols
from sympy.ntheory.modular import crt
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_factor_sqf

z = symbols("z")
D = z*z*(1+z)
g = Poly((1-6*D-z)*(1+z)*(1+6*D)*(1+3*D)*(1+2*D), z, domain=QQ)
T = [Poly(0, z, domain=QQ), Poly(1, z, domain=QQ)]
for i in range(1, 9):
    T.append(T[-1]+Poly((g.nth(i)-(T[-1]**2).nth(i))*z**i/2, z, domain=QQ))
small = (2, 3, 5, 7, 11, 13, 17, 23, 31, 73, 109)


def need(condition, message):
    if not condition:
        raise ValueError(message)


def norm(m, h, a, b):
    A = 2*h*z**m+a*z*T[m-1].as_expr()+b*T[m].as_expr()
    v = Poly(A**2, z, domain=QQ)-g*Poly((a*z+b)**2, z, domain=QQ)
    f = v.exquo(Poly(4*z**m, z, domain=QQ))
    return f.clear_denoms(convert=True)[1].primitive()[1]


def real_fibres():
    # The two nonconstant coefficients from the octic, then a new order-nine section.
    for m, qs in ((8, [18481, 353, 21649, 2113]), (9, [397])):
        conditions = {p*p: (0, p) for p in qs}
        for p in small:
            w = p**(4 if p == 2 else 1)
            conditions[w**m*p] = (0, -w**m) if m % p else (-w**(m-1), 0)
        M = prod(conditions)
        a, b = [int(crt(list(conditions), col)[0]) for col in zip(*conditions.values())]
        if m == 8:
            octic = norm(m, 1+M*2**96, a, b)
            need(octic.count_roots() == 0, "octic has a real place")
        else:
            r = 256
            good = norm(m, 1+M*r**m, a-4*r*M, b+M)
            bad = norm(m, 1+M*r**m, a, b+M)
            need(good.count_roots() == 3 and bad.count_roots() == 1, "real chamber")
            need(good.discriminant() < 0 < bad.discriminant(), "wrong sign fields")
            return good


def certify_finite(f):
    p, m = 397, 9
    need(isprime(p) and (p-1) % (2*m) == 0 and f.LC() % p
         and all(f.nth(j) % p == 0 for j in range(m)) and f.TC() % (p*p),
         "wrong tame contact")
    for l in small:
        scale = l**(4 if l == 2 else 1)
        v = [int(f.nth(i))*scale**i for i in range(m+1)]
        F = Poly.from_list([t//gcd(*v) for t in reversed(v)], z, modulus=l)
        need(F.degree() == m and F.gcd(F.diff()).degree() == 0, ("ramified", l))
    a, b = f.diff(), f.mul_ground(m)-f.diff()*Poly(z, z)
    rows = [[u.nth(j-i) if i <= j else 0 for j in range(2*m-2)]
            for u in (a, b) for i in range(m-1)]
    A = Matrix(rows)
    d = abs(int(A.det(method="domain-ge")))
    need(d > 0, "singular form")
    # At infinity the leading two coefficients can vanish together.
    # The surviving cofactor can lie off the diagonal.
    for i, j in [(0, 0), (2*m-3, 2*m-3), (m-2, 2*m-3), (m-1, 0)]:
        d = gcd(d, int(A.minor_submatrix(i, j).det(method="domain-ge")))
    for l in [*small, p]:
        while d % l == 0:
            d //= l
    need(d == 1, "unresolved inertia")
    patterns = {}
    for q in primerange(11, 4000):
        v = [int(t) % q for t in f.all_coeffs()]
        F = Poly.from_list(v, z, modulus=q)
        if not v[0] or F.gcd(F.diff()).degree():
            continue
        degrees = tuple(sorted(len(w)-1 for w in gf_factor_sqf(v, q, ZZ)[1]))
        if degrees in ((9,), (1, 8)):
            patterns.setdefault(degrees, q)
        if [i for i in degrees if i % 2 == 0] == [2]:
            patterns.setdefault("swap", (q, degrees))
        if len(patterns) == 3:
            print("Nonic Frobenius", patterns)
            return
    raise ValueError(("missing permutation", patterns))


if __name__ == "__main__":
    need(argv[1:] == ["--self-test"], "use --self-test")
    certify_finite(real_fibres())
    print("Totally imaginary octic. Nonic with three real places and a one-real-place control.")
