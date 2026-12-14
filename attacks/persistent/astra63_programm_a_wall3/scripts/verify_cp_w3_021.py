#!/usr/bin/env python3
"""Test the two angular integrals and the stable fibre changes of the sextic."""
import argparse
from math import exp, gamma, isclose, log, pi
from scipy.integrate import quad
from scipy.special import ellipkm1
from sympy import Poly, Symbol, discriminant, gcd

X = Symbol("X")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def moments(L):
    # Integrate log radius on the inner half, folding the outside by inversion.
    # The angular integral is a complete elliptic integral after tan(theta/2).
    a, c = exp(-L), exp(L)

    def radial(u, j):
        r, z = exp(u), exp(3*u)
        gap = ((z-a)/(z+a)*(z-c)/(z+c))**2
        ang = 4*ellipkm1(gap)/((z+a)*(z+c))
        return ang*(r**(2+j)+r**(4-j))

    cuts = [-L/3-32, -L/3-1, -L/3]
    if L > 3:
        cuts.append(-L/3+1)
    cuts.append(0)
    return tuple(sum(quad(radial, lo, hi, args=(j,), epsabs=1e-84,
                          epsrel=1e-9, limit=200)[0]
                     for lo, hi in zip(cuts, cuts[1:])) for j in (0, 1))


def local_tests():
    # beta=1 gives a=1. The point of the control is the repeated discriminant
    # in the short chart and the disappearance of all repeated roots at 3.
    b = 1727
    J = Symbol("J")
    disc = Poly(discriminant(X**6+2*J*X**3+1, X), J).rem(Poly(J**2+b, J))
    D = abs(int(disc.as_expr()))

    def valuation(n, ell):
        v = 0
        while n % ell == 0:
            n //= ell
            v += 1
        return v

    require((valuation(D, 2), valuation(D, 3)) == (24, 15), "short sextic")
    residue = Poly((X**3+X)**2+1, X, modulus=3)
    require(gcd(residue, residue.diff()).degree() == 0, "ternary chart")
    old = Poly((X**3+1)**2, X, modulus=3)
    require(gcd(old, old.diff()).degree() > 0, "singular control")
    # At 2 the two branch sections in the Y-chart meet at the three
    # geometric roots, not just the rational one.
    dyadic = Poly(X**3+1, X, modulus=2)
    require(sorted(h.degree() for h, _ in dyadic.factor_list()[1]) == [1, 2],
            "dyadic branch intersection")


def main():
    local_tests()
    J = pi*gamma(1/3)*gamma(1/6)/(3*gamma(2/3)*gamma(5/6))
    t0, t1 = moments(24)
    u0, u1 = moments(72)
    require(isclose(exp(48)*u0, J, rel_tol=1e-7), "central area constant")
    require(isclose((exp(72)*u1-exp(24)*t1)/48, 4*pi/3, rel_tol=1e-7),
            "middle annulus coefficient")
    slope = (log(t0*t1)-log(u0*u1)+log(3))/48
    require(abs(slope-5/3) < 0.002, "determinant slope")
    print("Central area, double annular coefficient and determinant growth "
          "agree with the independent radial computation.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
