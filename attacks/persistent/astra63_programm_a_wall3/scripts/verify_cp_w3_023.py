#!/usr/bin/env python3
"""Distinguish two quadratic abscissae inert at the same multiplicative prime."""
from argparse import ArgumentParser
from fractions import Fraction as F
from sympy import Poly, QQ, Symbol, kronecker_symbol

T = Symbol("T")
B = 11**6


def require(ok, why):
    if not ok:
        raise ValueError(why)


def order(a, l):
    if not a:
        raise ValueError("unexpected zero")
    e = 0
    while a % l == 0:
        a //= l
        e += 1
    return e


def val(x, l):
    q = F(x)
    return order(q.numerator, l)-order(q.denominator, l)


def double(poly):
    g = Poly(T**3+T**2+B*T, T, domain=QQ)
    numerator = Poly((T*T-B)**2, T, domain=QQ)
    return (numerator*(4*g).invert(poly)).rem(poly)


def main():
    c = F(41*11**4, 5**4)
    independent = Poly(T**2-c, T, domain=QQ)
    translated = Poly(T**2-F(11**3, 19**2)*T+B, T, domain=QQ)
    for poly in (independent, translated):
        disc = F(poly.discriminant())
        unit = disc.numerator*disc.denominator
        require(poly.is_irreducible and val(disc, 11) % 2 == 0 and
                kronecker_symbol(unit//11**order(unit, 11), 11) == -1,
            "abscissa field not inert")
    require(double(independent).degree() == 1 and double(translated).degree() == 0,
            "wrong line stabilizer")
    require(double(translated).LC() == -F(307828210921, 814416),
            "translation by the rational two-torsion point")
    # The two abscissae of P+P' and P-P' have a rational polynomial.
    # Compute it by eliminating the two possible ordinate products.
    d = 4*c
    fsum, fprod = 2*c, c*c-c*(c+B)**2
    sums = Poly((d*(T+1)-fsum)**2-4*fprod, T, domain=QQ).monic()
    _, u, v = sums.all_coeffs()
    require(fprod < 0 and val(u, 41) == 0 and val(v, 41) == -1,
            "formal depths above 41")
    require(val(u, 11) == 0 and val(v, 11) == 4, "phase cancellation above 11")
    require(all((1-4*B) % ell for ell in (41, 5, 19)), "bad formal witness")
    print("At 41 the good formal depths split equally. At 11 one sum returns "
          "to phase zero. A torsion translate instead descends after doubling.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
