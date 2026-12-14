#!/usr/bin/env python3
"""An actual quartic abscissa and the optimal simultaneous pole debit."""
from argparse import ArgumentParser
from itertools import product
import numpy as np
from scipy.optimize import linear_sum_assignment
from sympy import Matrix, isprime


def require(ok, message):
    if not ok:
        raise ValueError(message)


def tangent_test():
    # k=Q(sqrt(d)), beta=10368+sqrt(d), t^4=d, X=2+t/49.
    # At 17, write the ordinate of each multiple in units of the first one.
    d, b, l = 107433217, 1727, 17
    require(d == 17*593*10657 and d % l**2 and isprime(79) and isprime(787),
            "wrong ramified field or split support")
    A, B = 3*b, 2*b**2*10368
    f = 8+2*A+B
    require(f % l and d % 7, "singular tangent or missing formal witness")
    points = [(2, 1)]
    for _ in range(8):
        x, y = points[-1]
        if x == 2:
            require(y == 1, "unexpected return at 17")
            slope = (3*x*x+A)*pow(2*f, -1, l) % l
        else:
            slope = (y-1)*pow(x-2, -1, l) % l
        u = (f*slope*slope-x-2) % l
        points.append((u, (slope*(2-u)-1) % l))
    # Mod t the derivative of X([j]P) is j*y_j/49 by the invariant differential.
    # The conjugate difference supplies the same nonzero factor to each derivative
    # column of order one. Remove that scalar before computing the determinant.
    n = 3
    mat = Matrix([[pow(x, j, l)*pow(i*y, k, l) % l
                   for k in range(n) for j in range(2*(n-1-k)+1)]
                  for i, (x, y) in enumerate(points, 1)])
    require(mat.det() % l == 16, "diagonal order not attained")
    without_index = Matrix([[pow(x, j, l)*pow(y, k, l) % l
                             for k in range(n) for j in range(2*(n-1-k)+1)]
                            for x, y in points])
    require(without_index.det() % l == 0, "omitted multiplication differential")


def pole_test():
    # Costs scaled by 36 on the sixths grid. Optimize both column indices jointly.
    n = 4
    grid = np.array(list(product(range(n), repeat=2)), dtype=np.int64)

    def minimum(r):
        costs = 6*(r @ grid.T)
        i, j = linear_sum_assignment(costs)
        return int(costs[i, j].sum()+(n-1)*(r*r-6*r+6).sum())

    require(minimum(grid) == 240, "optimal two-pole loss")
    dependent = grid.copy()
    dependent[:, 1] = dependent[:, 0]
    require(minimum(dependent) > 240, "correlated pole constraint was lost")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    tangent_test()
    pole_test()
    print("Quartic ramification attains the diagonal valuation. "
          "Independent pole positions attain the simultaneous loss.")
