#!/usr/bin/env python3
"""A genuine rank defect, the surviving special-fibre maps and their short returns."""
from argparse import ArgumentParser
from fractions import Fraction
from sympy import Poly, Symbol, QQ, resultant

T, X, Y, h = map(Symbol, "TXYh")
L = 73


def require(ok, why):
    if not ok:
        raise ValueError(why)


def rank_failure():
    # E_h: y^2=x^3-2*A*x^2+(A^2-4*B)*x after the order-two quotient.
    a, b = 3*h+L, 3*h*h+2*L*h+1
    A, B = -2*a, a*a-4*b
    poly = Poly(h*h+L*h+1, h, domain=QQ)
    j = Poly(256*(A*A-3*B)**3, h, domain=QQ)
    den = Poly(B*B*(A*A-4*B), h, domain=QQ)
    require(poly.is_irreducible and (j*den.invert(poly)).rem(poly).degree() == 1,
            "isomorphic or nonconjugate targets")
    # Recover the relation from the two degree-two maps, not from point sampling.
    F = T*(T+h)-X*(T-h)
    G = T*(T-h)+Y*(T+h)
    rel = Poly(resultant(F, G, T).subs(h, 27), X, Y, modulus=L)
    require(rel.degree_list() == (2, 2), "bidegree of the residual relation")
    diagonal = Poly(rel.as_expr().subs(Y, X), X, modulus=L)
    require(diagonal.degree() == 3 and diagonal.eval(27) == 0 and
            diagonal.diff().eval(27) == 0, "specialized diagonal contact")


def image(x, y, t):
    if x == t:
        return None
    u = (x-t) % L
    v = pow(u, -1, L)
    a, b = (u+3*t-2*v) % L, y*(1+2*v*v) % L
    return (a, b) if t == 27 else (-a % L, 27*b % L)


def short_returns():
    pts = [(x, y) for x in range(L) for y in range(L) if (y*y-x*x*x-x) % L == 0]
    same, opposite = set(), set()
    for x, y in pts:
        a, b = image(x, y, 27), image(x, y, 46)
        if a is None or b is None:
            continue
        if a == b:
            same.add((x, y))
        if a == (b[0], -b[1] % L):
            opposite.add((x, y))
    require(same == {(0, 0), (1, 32), (1, 41)} and
            len(opposite) == 3 and {t[0] for t in opposite} == {0, L-1},
            "the two residual kernels")
    # x=1+73/49 gives a formal point at 7 and order exactly four at 73.
    x = Fraction(122, 49)
    require(x.denominator == 7**2 and (L*L-4) % 7 != 0, "formal witness")
    double = (x*x-1)**2/(4*x*(x*x+L*x+1))
    require(double.numerator % L**2 == 0 and double.numerator % L**3 != 0
            and double.denominator % L, "mistaken order-two return")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    rank_failure()
    short_returns()
    print("Distinct conjugate quotients, bidegree defect and both residual "
          "kernels verified. The chosen point returns first at order four.")
