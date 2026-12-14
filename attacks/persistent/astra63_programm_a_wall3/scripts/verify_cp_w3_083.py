#!/usr/bin/env python3
"""Both centre shapes over Q via exact modular correspondences."""
from sys import argv
from sympy import Poly, QQ, Rational, groebner, resultant, symbols


def modular_two(x, y):
    return (x**3+y**3-x**2*y**2 + 1488*x*y*(x+y)-162000*(x**2+y**2)
            +40773375*x*y+8748000000*(x+y)-157464000000000)


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    x, y, z = symbols("x y z")
    edge = 27*x**2+179268*x+545338513
    vertex = modular_two(Rational(-6912, 23), x)
    paths = resultant(modular_two(x, z), modular_two(z, y), z)
    for P, distance in [(edge, 1), (vertex, 2)]:
        f = Poly(P, x, domain=QQ)
        if not f.is_irreducible or f.monic().all_coeffs()[-1].q == 1:
            raise RuntimeError(f"expected a nonintegral full orbit: {P}")
        other = Poly(P.subs(x, y)-P, x, y).exquo(Poly(y-x, x, y)).as_expr()
        ideal = groebner([P, other], y, x, domain=QQ)
        direct = ideal.reduce(modular_two(x, y))[1] == 0
        through = ideal.reduce(paths)[1] == 0
        if (direct, through) != (distance == 1, distance == 2):
            raise RuntimeError(f"wrong distances at {P}: {direct}, {through}")
    print("The quadratic orbit spans an edge; every distinct cubic pair lies at distance two.")


if __name__ == "__main__":
    main()
