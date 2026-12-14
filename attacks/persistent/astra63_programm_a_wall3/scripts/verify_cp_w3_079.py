#!/usr/bin/env python3
"""Congruence centralizers for one-branch families and the confusion at level 3."""
from sys import argv
from sympy import Matrix, eye, diag, zeros
from sympy.polys.domains import GF
from sympy.polys.matrices import DomainMatrix


def cycles(g):
    n = 2*g
    J = Matrix(n, n, lambda i, j: int(bool(i < j)) - int(bool(i > j)))
    # Loop the moving branch round a fixed one, then take the third power.
    return [((eye(n) + 2*eye(n)[:, i]*J[i, :])**3-eye(n))/3
            for i in range(n)]


def centralizer(dim, mats):
    columns = []
    for i in range(dim**2):
        unit = zeros(dim)
        unit[i//dim, i % dim] = 1
        columns.append(Matrix.vstack(*[(unit*M-M*unit).reshape(dim**2, 1)
                                       for M in mats]))
    table = Matrix.hstack(*columns)
    return dim**2 - DomainMatrix.from_Matrix(table).convert_to(GF(3)).rank()


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    a, b = cycles(2), cycles(1)
    groups = [(4, a, 1), (4, a[:-1], 2),
              (6, [diag(M, zeros(2)) for M in a] +
                  [diag(zeros(4), M) for M in b], 2),
              (8, [diag(M, M) for M in a], 4)]
    for dimension, generators, expected in groups:
        got = centralizer(dimension, generators)
        if got != expected:
            raise RuntimeError(f"centralizer in dimension {dimension}: {got}")
    print("Normalized congruence operators distinguish the full, omitted, independent and diagonal cases.")


if __name__ == "__main__":
    main()
