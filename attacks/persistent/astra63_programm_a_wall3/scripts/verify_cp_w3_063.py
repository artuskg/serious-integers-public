#!/usr/bin/env python3
"""A four-dimensional symplectic similitude example with cyclically trivial classes."""
import argparse
from itertools import product


def image(v):
    a, b = v
    return {(int(a*x+b*y) % 5, int(b*x+2*a*y) % 5)
            for x, y in product(range(5), repeat=2)}


def value(basis, v):
    (x, y), (z, w) = basis
    a, b = v
    return ((x*a+z*b) % 5, (y*a+w*b) % 5)


def solve():
    vectors = list(product(range(5), repeat=2))
    fibers = {v: image(v) for v in vectors}
    if fibers[0, 0] != {(0, 0)} or any(
            len(fibers[v]) != 25 for v in vectors if v != (0, 0)):
        raise ValueError("the pencil is not anisotropic")
    # Linear assignments are determined by their values on the diagonal and swap.
    assignments = {b for b in product(vectors, repeat=2)
                   if all(value(b, v) in f for v, f in fibers.items())}
    inner = {((x, 2*y % 5), (y, x)) for x, y in vectors}
    if not inner < assignments or len(assignments)//len(inner) != 25:
        raise ValueError("cyclic cohomology did not have dimension two")
    witness = ((1, 0), (0, 0))
    if witness not in assignments-inner:
        raise ValueError("local witness is an ordinary coboundary")
    # Over a split pencil the two singular lines impose extra conditions.
    split = {(a, b): {((a*x+b*y) % 5, (b*x+a*y) % 5) for x, y in vectors}
             for a, b in vectors}
    allowed = {b for b in product(vectors, repeat=2)
               if all(value(b, v) in f for v, f in split.items())}
    split_inner = {((x, y), (y, x)) for x, y in vectors}
    if allowed != split_inner or witness in allowed:
        raise ValueError("split case failed to kill cyclic defect")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    solve()
    print("PASS: nonsplit cyclic defect survives, split comparator has none")
