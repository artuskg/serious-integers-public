#!/usr/bin/env python3
"""Fixed subrings of actual infinitesimal translations and primitive indices."""
import argparse
from itertools import product

from sympy import Matrix


def vp(z, p):
    if not z:
        return 10**6
    a = 0
    while z % p == 0:
        a += 1
        z //= p
    return a


def algebra(p, lower):
    e = len(lower)
    basis = [tuple(int(k == i) for k in range(e)) for i in range(e)]
    zero = (0,) * e

    def add(x, y):
        return tuple(a + b for a, b in zip(x, y))

    def mul(x, y):
        z = [0] * (2*e-1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                z[i+j] += a*b
        for k in range(2*e-2, e-1, -1):
            for j, a in enumerate(lower):
                z[k-e+j] -= z[k]*a
        return tuple(z[:e])

    def order(x):
        return min(e*vp(a, p) + i for i, a in enumerate(x))

    def eps_eval(coeff, velocity):
        real = tangent = zero
        for a in reversed(coeff):
            tangent = add(mul(tangent, basis[1]), mul(real, velocity))
            real = add((a,) + zero[1:], mul(real, basis[1]))
        return tangent

    def power_index(x):
        columns = [basis[0]]
        for _ in range(e-1):
            columns.append(mul(columns[-1], x))
        return vp(int(Matrix(columns).det()), p)

    depth = order(eps_eval(lower + (1,), basis[0]))
    mod = p**((depth + e-1)//e)
    velocities = [basis[0]]
    for _ in range(depth):
        velocities.append(mul(velocities[-1], basis[1]))
    reps = [(0,) + x for x in product(range(mod), repeat=e-1)]
    observed = []
    for c in range(depth+1):
        fixed = [x for x in reps
                 if order(eps_eval(x, velocities[depth-c])) >= depth]
        expected = [max(0, (c-i+e)//e - vp(i, p)) for i in range(1, e)]
        if len(fixed)*p**sum(expected) != len(reps) or any(
                any(vp(x[i], p) < a for i, a in enumerate(expected, 1))
                for x in fixed):
            raise ValueError(("unexpected fixed algebra", p, lower, c))
        observed.append(sum(expected))
    if (p, lower) == (2, (-2, 0, 0, 0)):
        if observed[-1] != 8 or power_index((0, 8, 4, 0)) != 17:
            raise ValueError("wild order index or primitive index lost")
        # All parity classes of linear combinations of the last order basis.
        if min(power_index((0, a, b, c)) for a in (0, 8)
               for b in (0, 4) for c in (0, 8)) != 17:
            raise ValueError("smaller primitive generator found")
    return depth, observed[-1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    cases = {(2, (-2, 0, 0, 0)): (11, 8),
             (2, (2, 0, 0, 2)): (6, 4),
             (3, (-3, 0, 0)): (5, 4),
             (5, (-5, 0, 0, 0)): (3, 3)}
    for data, expected in cases.items():
        result = algebra(*data)
        if result != expected:
            raise ValueError((data, expected, result))
    print("PASS: tame and wild dual-number fixed orders and primitive index gap")
