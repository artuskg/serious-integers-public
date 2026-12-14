#!/usr/bin/env python3
"""An honest signed orbit with joint pole rank exceeding every element rank."""
import argparse
from fractions import Fraction as F
from itertools import product
from sympy import Matrix, factorint, legendre_symbol


def val(x, p):
    if not x:
        raise ValueError("unexpected infinite depth")
    return int(factorint(x.numerator).get(p, 0)
               - factorint(x.denominator).get(p, 0))


def orbit():
    xs = (1, 4, 9, 5)
    ds = [x**3 + x*x + 625 for x in xs]
    disc = -16*625*(4+27*625)
    for i, d in enumerate(ds):
        if not any(p > 3 and disc % p and n % 2 and
                   all(u % p for j, u in enumerate(ds) if j != i)
                   for p, n in factorint(d).items()):
            raise ValueError("independent good inertia witness lost")
    signs = []
    for d in ds:
        a = val(d, 5)
        signs.append(((-1)**a, int(legendre_symbol(d//5**a, 5))))
    g = {tuple(i**r*j**s for i, j in signs) for r, s in product(range(2), repeat=2)}
    if len(g) != 4 or max(t.count(-1) for t in g) != 2:
        raise ValueError("wrong local square classes")
    rows = list(product((1, -1), repeat=4))
    differences = Matrix([[v*(a-1) for v, a in zip(u, t)] for u in rows for t in g])
    if differences.rank() != 3 or any(differences[:, 3]):
        raise ValueError("joint codimension is not three")
    # Distinct pole components: nonsingular reduction vs non-node on the cycle.
    if any(x % 5 == 0 for x in xs[:3]) or val(xs[3], 5) != 1 or val(disc, 5) != 4:
        raise ValueError("wrong pole components")
    moved = [i for i, d in enumerate(ds) if val(d, 3) % 2]
    if disc % 3 == 0 or moved != [0, 1]:
        raise ValueError("wrong good inertia action")
    for i in moved:
        x = xs[i]
        x2 = F((3*x*x+2*x)**2, 4*ds[i]) - 1 - 2*x
        if val(x2, 3) != -1:
            raise ValueError("doubling did not enter the expected formal disk")


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--self-test", required=True, action="store_true")
    arg.parse_args()
    orbit()
    print("PASS: independent global signs, larger joint pole rank,"
          " and simultaneous good formal depths")
