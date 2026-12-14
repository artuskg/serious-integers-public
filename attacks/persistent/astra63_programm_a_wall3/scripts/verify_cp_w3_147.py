#!/usr/bin/env python3
"""Exact degree-eight section. Use a binary discriminant and cofactors, not its factorization."""
from math import gcd, prod
from sys import argv

from sympy import Matrix, Poly, QQ, isprime, primerange, symbols
from sympy.ntheory.modular import crt
from sympy.polys.galoistools import gf_factor_sqf
from sympy.polys.domains import ZZ

z = symbols("z")
X = z**2*(1+z)
x = 1-6*X
ds = (1+z, 1+6*X, 1+3*X, 1+2*X)
G = Poly((x-z)*prod(ds), z, domain=QQ)
m, q0 = 8, 11
small = (2, 3, 5, 7, 11, 13, 17, 23, 31, 73, 109)
nu = {p: 4 if p == 2 else 1 for p in small}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def section():
    T = Poly(1, z, domain=QQ)
    for i in range(1, m):
        if i == m-1:
            T6 = T
        T += Poly((G.nth(i)-(T*T).nth(i))*z**i/2, z, domain=QQ)
    ell = 2*m*q0
    shared = []
    local = {}
    for j in range(1, 5):
        q = next(v for v in range(1+ell*j, 10**5, 8*ell) if isprime(v))
        shared.append(q)
        local[q*q] = (0, q)
    for p, a in nu.items():
        local[p**(a*m+1)] = (-p**(7*a), 0) if m % p == 0 else (0, -p**(8*a))
    c, b = [int(crt(list(local), v)[0]) for v in zip(*local.values())]
    h = 1+prod(local)*2**96
    A = 2*h*z**m+c*z*T6.as_expr()+b*T.as_expr()
    B = c*z+b
    norm = (Poly(A**2, z, domain=QQ)-G*Poly(B**2, z, domain=QQ)).exquo(
        Poly(4*z**m, z, domain=QQ))
    f = norm.clear_denoms(convert=True)[1].primitive()[1]
    return f, shared


def scaled(f, p, a):
    v = [int(f.nth(i))*p**(a*i) for i in range(m+1)]
    h = gcd(*v)
    return Poly.from_list([(w//h) % p for w in reversed(v)], z, modulus=p)


def binary_test(f, shared):
    # dehomogenize the two homogeneous partials of F(X,Y)=Y^m f(X/Y)
    fx = f.diff()
    fy = f.mul_ground(m)-fx*Poly(z, z)
    require(fx.degree() == m-1 and fy.degree() <= m-1, "binary degree")
    mat = Matrix([[w.nth(i-j) if i >= j else 0 for i in range(2*m-2)]
                  for w in (fx, fy) for j in range(m-1)])
    d = abs(int(mat.det(method="domain-ge")))
    require(d != 0, "multiple geometric zero")
    for i in (0, 2*m-3, 1, m-1):
        d = gcd(d, int(mat.minor_submatrix(i, i).det(method="domain-ge")))
    for p in (*shared, *small):
        while d % p == 0:
            d //= p
    require(d == 1, ("possible remaining common cofactor divisor", d))


def add_word(basis, word):
    while word:
        j = word.bit_length()-1
        if j not in basis:
            basis[j] = word
            return True
        word ^= basis[j]
    return False


def frobenius(f):
    cycle = swap = None
    basis, words = {}, []
    for p in primerange(m+1, 3000):
        a = [int(w) % p for w in f.all_coeffs()]
        H = Poly.from_list(a, z, modulus=p)
        if not a[0] or H.gcd(H.diff()).degree():
            continue
        degrees = sorted(len(w)-1 for w in gf_factor_sqf(a, p, ZZ)[1])
        if degrees == [1, 7] and cycle is None:
            cycle = p
        if [r for r in degrees if not r % 2] == [2] and swap is None:
            swap = p
        if degrees.count(1) >= 3 and len(basis) < len(ds):
            roots = []
            for t in range(p):
                if H.eval(t):
                    continue
                vals = [int(w.subs(z, t)) % p for w in ds]
                if min(vals) > 0:
                    roots.append((t, sum((pow(v, (p-1)//2, p) == p-1) << i
                                         for i, v in enumerate(vals))))
            if len(roots) >= 3:
                for t, w in roots[1:]:
                    if add_word(basis, w ^ roots[0][1]):
                        words.append((p, roots[0][0], t))
        if cycle and swap and len(basis) == len(ds):
            return cycle, swap, words
    raise ValueError(("insufficient Frobenius data", cycle, swap, words))


def main():
    require(argv[1:] == ["--self-test"], "use --self-test")
    require(all(int(G.eval(a)) % q0 for a in range(1, 5)), "ramified marking prime")
    h = abs(int(G.discriminant()))
    require(h != 0, "singular cover")
    for p in small:
        while h % p == 0:
            h //= p
    require(h == 1, "coverage of bad reduction")
    f, shared = section()
    require(f.degree() == m and 2**m*sum(map(abs, f.all_coeffs()[1:])) < abs(f.LC()),
            "archimedean bound")
    for p in shared:
        require(p > m*m and (p-1) % (2*m*q0) == 0 and f.LC() % p and
                all(f.nth(i) % p == 0 for i in range(m)) and f.TC() % (p*p),
                ("Eisenstein failure", p))
    for p, a in nu.items():
        H = scaled(f, p, a)
        want = z**m-(z if m % p == 0 else 1)
        require(H.monic() == Poly(want, z, modulus=p) and H.gcd(H.diff()).degree() == 0,
                ("wrong unramified local shape", p, H))
    binary_test(f, shared)
    cycle, swap, words = frobenius(f)
    bad = Poly(z**m-1, z, modulus=2)
    require(bad.gcd(bad.diff()).degree() > 0, "missed inseparable boundary")
    print("Eisenstein primes", shared, "7-cycle and transposition power", cycle, swap)
    print("Independent sign differences (prime, first residue, second residue)", words)
    print("The common divisor of the binary determinant and selected cofactors has no stray prime.")


if __name__ == "__main__":
    main()
