#!/usr/bin/env python3
"""Generate the integral matrix algebra of coupled and twisted Tate models."""
import argparse
from math import lcm
from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form


def up(x):
    return Matrix([[1, x], [0, 1]])


def lo(x):
    return up(x).T


def pack(g, h):
    return g.reshape(4, 1).col_join(h.reshape(4, 1))


def action(g, h, vec):
    return pack(g * vec[:4, :].reshape(2, 2), h * vec[4:, :].reshape(2, 2))


def costs(generators):
    basis = pack(eye(2), eye(2))
    while True:
        new = hermite_normal_form(basis.row_join(Matrix.hstack(
            *(action(g, h, vec) for vec in basis.columnspace()
              for g, h in generators))))
        if basis == new:
            break
        basis = new
    if basis.cols != 8:
        raise ValueError("rationally inseparable blocks")
    return tuple(lcm(*(int(x.q) for x in row)) for row in basis.inv().T.tolist())


def main():
    ident = eye(2)
    shared = [(up(1), up(1)), (lo(1), lo(1))]
    graph = costs(shared + [(up(257), ident)])
    twist = costs(shared + [(up(257), -ident)])
    sparse = costs([(up(20), -ident), (lo(12), ident),
                    (ident, up(12)), (ident, lo(20))])
    if graph != (257,)*8 or twist != (1,)*8:
        raise ValueError(("incorrect joint obstruction", graph, twist))
    if sparse != (240, 40, 12, 240, 240, 12, 20, 240):
        raise ValueError(("unexpected thick unipotent algebra", sparse))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    main()
    print("PASS: graph obstruction, change under twisting and diagonal loss")
