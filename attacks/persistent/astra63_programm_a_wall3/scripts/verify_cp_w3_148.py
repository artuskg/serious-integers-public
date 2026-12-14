#!/usr/bin/env python3
"""Degree-18 marked sections with mixed and empty tame genus data."""
from math import gcd, prod
from sys import argv

from sympy import Matrix, Poly, QQ, primerange, symbols
from sympy.ntheory.modular import crt
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_factor_sqf

z = symbols("z")
D = z*z*(1+z)
G = Poly((1-z-6*D)*(1+z)*(1+6*D)*(1+3*D)*(1+2*D), z, domain=QQ)
m = 18
small = (2, 3, 5, 7, 11, 13, 17, 23, 31, 73, 109)
T = [Poly(0, z, domain=QQ), Poly(1, z, domain=QQ)]
for j in range(1, m):
    T.append(T[-1]+Poly(z**j*(G.nth(j)-(T[-1]**2).nth(j))/2, z, domain=QQ))


def require(flag, error):
    if not flag:
        raise ValueError(error)


def norm(c, n=m):
    A = Poly(2*c[0]*z**n, z, domain=QQ)
    B = Poly(0, z, domain=QQ)
    for i in range(7, n+1):
        if c.get(i, 0):
            y = Poly(c[i]*z**(n-i), z, domain=QQ)
            A += T[i]*y
            B += y
    F = (A*A-G*B*B).exquo(Poly(4*z**n, z, domain=QQ))
    return F.clear_denoms(convert=True)[1].primitive()[1]


def reduce(f, p):
    return Poly.from_list([int(v) % p for v in f.all_coeffs()], z, modulus=p)


def simple(f, p, n):
    h = reduce(f, p)
    return h.degree() == n and h.gcd(h.diff()).degree() == 0


def monic_lift(f, p):
    a = pow(int(f.LC()), -1, p*p)
    return Poly.from_list([int(v)*a % (p*p) for v in f.all_coeffs()], z)


def transverse(f, r, p):
    diff = monic_lift(f, p)-monic_lift(r, p)**2
    if any(v % p for v in diff.all_coeffs()):
        return False
    error = Poly.from_list([int(v)//p for v in diff.all_coeffs()], z)
    return reduce(error, p).gcd(reduce(r, p)).degree() == 0


def prove_no_others(f, allowed):
    # Bezout matrix. Common projective roots of the two degree-17 partials
    # give null vectors (and higher jets for multiple common roots).
    a, b = f.diff(), f.mul_ground(m)-f.diff()*Poly(z, z)
    k = m-1
    mat = [[0]*k for _ in range(k)]
    for i in range(1, k+1):
        for j in range(i):
            c = a.nth(i)*b.nth(j)-b.nth(i)*a.nth(j)
            for t in range(i-j):
                mat[i-1-t][j+t] += c
    B = Matrix(mat)
    v = abs(int(B.det(method="domain-ge")))
    require(v > 0, "singular form")
    for i in (0, k-1, 1):
        v = gcd(v, int(B.minor_submatrix(i, i).det(method="domain-ge")))
    for p in allowed:
        while v % p == 0:
            v //= p
    require(v == 1, ("unresolved cofactor divisor", v.bit_length()))


def group_tests(f):
    free = swap = None
    for p in primerange(19, 1000):
        if not simple(f, p, m):
            continue
        factors = gf_factor_sqf([int(v) % p for v in f.all_coeffs()], p, ZZ)[1]
        degrees = sorted(len(w)-1 for w in factors)
        if min(degrees) > 7 and free is None:
            free = p, degrees
        if [j for j in degrees if j % 2 == 0] == [2] and swap is None:
            swap = p, degrees
        if free and swap:
            return free, swap
    raise ValueError("missing permutation witness")


def witness(data):
    local = {}
    for p in small:
        a = 4 if p == 2 else 1
        h = m if m % p else m-1
        local[p**(m*a+1)] = {h: -p**(a*h)}
    R = norm({0: 1, 9: 1}, 9)
    for p, e in data.items():
        if e == 2:
            # square of 1+b_9, plus p, with b_i=(w+T[i])/(2 z^i)
            local[p*p] = {0: 1+p, 9: 2}
            for j in range(9):
                top, bottom = T[9].nth(j).as_numer_denom()
                local[p*p][m-j] = int(top)*pow(int(bottom), -1, p*p) % (p*p)
        else:
            n = m//e
            local[p**(n+1)] = {m: p**n}
    residual = norm({0: 1, 7: 1}, 7)
    q = next(p for p in primerange(19, 300) if p not in small and (p-1) % 11
             and residual.TC() % p and simple(residual, p, 7))
    local[q*q] = {7: 1, m: q}
    c = {j: int(crt(list(local), [a.get(j, int(j == 0)) for a in local.values()])[0])
         for j in [0, *range(7, m+1)]}
    c[0] += prod(local)*2**120
    f = norm(c)
    require(f.degree() == m and abs(f.LC()) > 2**m*sum(map(abs, f.all_coeffs()[1:])),
            "archimedean control")
    for p in small:
        power = p**(4 if p == 2 else 1)
        w = [int(f.nth(j))*power**j for j in range(m+1)]
        H = Poly.from_list([v//gcd(*w) for v in reversed(w)], z, modulus=p)
        require(H.degree() == m and H.gcd(H.diff()).degree() == 0, ("small place", p))
    for p, e in data.items():
        require((p-1) % (2*m*11) == 0 and p > m*m and f.LC() % p, "bad order")
        if e == 2:
            require(simple(R, p, 9) and transverse(f, R, p), "lost transverse square")
            require(not transverse(R**2, R, p), "missed nontransverse specialization")
        else:
            n = m//e
            require(all(f.nth(i) % (p**n) == 0 for i in range(m))
                    and f.TC() % (p**(n+1)), ("wrong Newton segment", p))
    h = reduce(f, q)
    require(h.degree() == m and h.gcd(h.diff()).monic().as_expr() == z**10
            and f.TC() % (q*q), "long cycle")
    prove_no_others(f, [*small, *data, q])
    print("Tame orders", data, "11-cycle at", q, "Frobenius witnesses", group_tests(f))


if __name__ == "__main__":
    require(argv[1:] == ["--self-test"], "use --self-test")
    primes = [p for p in primerange(m*m, 40000) if (p-1) % (2*m*11) == 0]
    witness(dict(zip(primes[:3], (2, 3, 6), strict=True)))
    witness({})
