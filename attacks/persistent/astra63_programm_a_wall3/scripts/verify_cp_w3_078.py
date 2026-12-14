#!/usr/bin/env python3
"""Degree-one Frobenius witnesses on a cover with arithmetic constants."""
from sys import argv
from sympy import Poly, symbols


def classes(poly, witnesses):
    z = poly.gens[0]
    result = set()
    for p, u in witnesses:
        if (7*int(poly.eval(u))-1) % p or not int(poly.diff().eval(u)) % p:
            raise RuntimeError(f"invalid residue lift at {p}")
        h = Poly(z**3-z-u, z, modulus=p)
        if not h.is_sqf:
            raise RuntimeError(f"ramified at {p}")
        shape = tuple(sorted(f.degree() for f, _ in h.factor_list()[1]))
        result.add((shape, pow(p-1, (p-1)//2, p) == 1))
    return result


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    z = symbols("z")
    all_classes = {(d, s) for d in ((1, 1, 1), (1, 2), (3,))
                   for s in (True, False)}
    for phi, tests in [
        (z**3+z+1, [(5, 1), (17, 14), (19, 2), (23, 15), (43, 34), (241, 4)]),
        (z**5-2*z*z+3, [(5, 3), (11, 3), (13, 10), (23, 9), (31, 5), (97, 62)]),
    ]:
        if classes(Poly(phi, z), tests) != all_classes:
            raise RuntimeError("missing arithmetic class")
    # On the square fibre the specialized discriminant is itself a square.
    # A 3-cycle witness shows that the cubic splitting group is exactly A3.
    if classes(Poly(z*z, z), [(19, 7)]) != {((3,), False)}:
        raise RuntimeError("the residual 3-cycle was lost")
    x = symbols("x")
    disc = Poly(x**3-x-z, x).discriminant()
    if Poly(disc-z*z, z).rem(Poly(7*z*z-1, z)) != Poly(0, z):
        raise RuntimeError("specialized discriminant does not drop")
    print("Cubic and quintic maps realize every arithmetic class; the square fibre drops to A3 on the cubic.")


if __name__ == "__main__":
    main()
