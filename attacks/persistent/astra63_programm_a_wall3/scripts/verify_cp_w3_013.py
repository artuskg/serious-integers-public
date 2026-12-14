#!/usr/bin/env python3
"""Check the sextic, both elliptic quotients, and the branch-node charts."""
import argparse
from sympy import Poly, discriminant, symbols, Rational, cancel


def require(ok, why):
    if not ok:
        raise ValueError(why)


def invariant(poly, x):
    a, b, c, _ = Poly(poly, x).all_coeffs()
    return cancel(256*(b*b-3*a*c)**3/(a*a*discriminant(poly, x)))


def symbolic():
    x, u, r = symbols("x u r")
    f = r*(x**3+1)-Rational(3, 2)*r*(x**2+x)+u*(x-x**2)
    sextic = f.subs(x, x*x)
    h = 4*u*u+27*r*r-4
    got = Poly(discriminant(sextic, x), u, domain="QQ[r]")
    require((got+Poly(64*r*r, u, domain="QQ[r]")).rem(Poly(h, u, domain="QQ[r]")).is_zero,
            "wrong odd support")
    for q in (f, (x**3*f.subs(x, 1/x)).expand()):
        num, den = cancel(invariant(q, x)-256/r**2).as_numer_denom()
        require(Poly(num, u, domain="QQ[r]").rem(Poly(h, u, domain="QQ[r]")).is_zero,
                "a quotient has the wrong invariant")
        require(not Poly(den, u, domain="QQ[r]").rem(Poly(h, u, domain="QQ[r]")).is_zero,
                "degenerate quotient")


def charts():
    # In odd characteristic every allowed unit chart must be separable,
    # including in characteristic 3 and at a zero of the odd coefficient u.
    x = symbols("x")
    seen = set()
    for q in (3, 5, 7, 11, 13, 17, 19, 31):
        h = 3*pow(2, -1, q)
        for r in range(1, q):
            for u in range(q):
                if (4*u*u+27*r*r-4) % q:
                    continue
                f = Poly(r*x**6-(h*r+u)*x**4+(u-h*r)*x*x+r, x, modulus=q)
                require(f.gcd(f.diff()).degree() == 0, "extra singular place")
                seen.add((q == 3, u == 0))
    require((True, False) in seen and (False, True) in seen, "exceptional fibres missing")
    # Compute singular sections by Newton correction in the two projective charts.
    # A linear perturbation can change thickness even with the same reduced fibre.
    for q, m in ((7, 7), (11, 3), (13, 6)):
        mod = q**(m+1)
        r = q**m
        for u in (1, -1):
            a = (u-3*r*pow(2, -1, mod)) % mod
            b = (-u-3*r*pow(2, -1, mod)) % mod
            for slope, expected in ((0, m), (q, 2)):
                t = 0
                for _ in range(m.bit_length()+1):
                    d = slope+2*a*t+4*b*t**3+6*r*t**5
                    e = 2*a+12*b*t*t+30*r*t**4
                    t = (t-d*pow(e, -1, mod)) % mod
                v = (r+slope*t+a*t*t+b*t**4+r*t**6) % mod
                require(v % q**expected == 0 and v % q**(expected+1) != 0, "changed thickness")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    symbolic()
    charts()
    print("Both elliptic quotients have the prescribed invariant. The two node charts retain the intended thickness and detect a changed smoothing parameter.")


if __name__ == "__main__":
    main()
