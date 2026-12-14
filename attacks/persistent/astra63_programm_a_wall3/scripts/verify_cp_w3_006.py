#!/usr/bin/env python3
"""Exact lattice tests for the reduced-norm division field."""
import argparse
from fractions import Fraction as F
from itertools import product
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form as hnf


def require(ok, label):
    if not ok:
        raise ValueError(label)


def mul(v, w):
    a, b, c, d = v
    x, y, z, t = w
    return (a*x-b*y+3*(c*z+d*t), a*y+b*x+3*(d*z-c*t),
            a*z-b*t+c*x+d*y, a*t+b*z-c*y+d*x)


def conj(v):
    return (v[0], *(-x for x in v[1:]))


def norm(v):
    a, b, c, d = v
    return a*a+b*b-3*c*c-3*d*d


def times(v, s):
    return tuple(x*s for x in v)


def minus(v, w):
    return tuple(x-y for x, y in zip(v, w))


one, i, j, k = tuple(tuple(int(a == b) for b in range(4)) for a in range(4))
basis = one, i, j, (F(1, 2),)*4
units = one, i, (2, 0, 1, 0), basis[-1]


def coords(v):
    a, b, c, d = v
    return (a-d, b-d, c-d, 2*d)


def lattice(vs):
    return hnf(Matrix([coords(v) for v in vs]).T.applyfunc(lambda a: a.p if a.q == 1 else None))


def left_gcd(a, b):
    while b != (0,)*4:
        t = times(mul(a, conj(b)), F(1, norm(b)))
        centers = [tuple(round(z-s)+s for z in t) for s in (0, F(1, 2))]
        w = min(centers, key=lambda v: sum(x*x for x in minus(t, v)[2:]))
        r = minus(a, mul(w, b))
        require(4*abs(norm(r)) <= 3*abs(norm(b)), "norm descent failed")
        a, b = b, r
    return a


def split_test(p, e):
    q = p**e
    x, y = next((x, y) for x in range(p) for y in range(p)
                if (x*x+y*y-3) % p == 0 and x)
    for a in range(1, e):
        x += (-(x*x+y*y-3)//(p**a)*pow(2*x, -1, p) % p)*p**a
    # Two complementary rank-one residue matrices via the split basis.
    seed = (3, 0, x, -y)
    seeds = (seed, conj(seed))
    gens = [left_gcd(times(one, q), h) for h in seeds]
    for g, h in zip(gens, seeds):
        require(abs(norm(g)) == q and all(x % q == 0 for x in mul(h, conj(g))),
                "principal ideal failed at split prime")
    # Only one congruence direction without unit translates loses half the lattice.
    g = gens[0]
    thin = [mul(b, conj(g)) for b in basis]
    require(abs(lattice(thin).det()) == q*q, "missing directional obstruction")
    thick = [mul(v, u) for u in units for v in thin]
    require(lattice(thick) == Matrix.eye(4), "orbit fails to give scalar divisions")
    require(lattice([mul(b, conj(a)) for a in gens for b in basis]) == Matrix.eye(4),
            "complementary seeds did not span")


def ramified_test(p, e):
    q = p**e
    pi = (1, 1, 0, 0) if p == 2 else j
    a = one
    for _ in range(e):
        a = mul(a, pi)
    # Independent enumeration using integral coordinates in the order.
    kernel = []
    for x, y, z, t in product(range(q), repeat=4):
        if ((2*x+t)**2+(2*y+t)**2-3*((2*z+t)**2+t*t)) % (4*q) == 0:
            kernel.append((x, y, z, t))
    require(len(kernel) == q*q, "ramified residue count")
    expected = hnf(Matrix(kernel).T.row_join(q*Matrix.eye(4)))
    got = lattice([mul(b, a) for b in basis])
    require(expected == got, "wrong ramified ideal")
    if e % 2:
        for s in (e//2, e//2+1):
            require(got != p**s*Matrix.eye(4), "odd depth falsely scalar")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    for case in ((5, 3), (7, 2), (11, 1), (31, 4), (97, 2)):
        split_test(*case)
    for case in ((2, 3), (2, 4), (3, 2), (3, 3)):
        ramified_test(*case)
    print("Split directional losses disappear under unit translates. Odd ramified layers are strictly intermediate.")


if __name__ == "__main__":
    main()
