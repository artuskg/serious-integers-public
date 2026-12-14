#!/usr/bin/env python3
"""Test the exact obstruction with nonsplit and normalizer representations."""
import argparse

from sympy import Matrix, eye
from sympy.polys.domains import GF
from sympy.polys.matrices import DomainMatrix

P = 257
ID = eye(2)
INV = Matrix.diag(1, -1)


def rank(rows):
    return DomainMatrix.from_Matrix(Matrix(rows)).convert_to(GF(P)).rank()


def algebra(gens):
    rows = [[1, 0, 0, 1] * len(gens[0])]
    for row in rows:
        for gen in gens:
            z = []
            for i, a in enumerate(gen):
                b = Matrix(2, 2, row[4*i:4*i+4])
                z.extend(list(a*b % P))
            if rank(rows + [z]) > len(rows):
                rows.append(z)
    return len(rows)


def intertwiners(src, dst):
    units = [Matrix(2, 2, list(eye(4).col(j))) for j in range(4)]
    cols = []
    for m in units:
        cols.append([z for g, h in zip(src, dst) for z in list((h*m-m*g) % P)])
    return 4-rank(cols)


def full_orbit():
    for a in range(P):
        t = Matrix([[a, 3], [1, a]])
        r, s = a, 1
        for j in range(1, P+2):
            if not s:
                break
            r, s = (a*r+3*s) % P, (r+a*s) % P
        if not s and j == P+1:
            return t
    raise ValueError("no nonsplit regular model")


def main():
    t = full_orbit()
    u = (t**5*pow(int(t.det()), -2, P)) % P
    source = (t, INV)
    iso = tuple((Matrix([[1, 3], [0, 1]])*v*Matrix([[1, -3], [0, 1]])) % P
                for v in source)
    alt = (u, INV)
    if intertwiners([t], [t]) != 2 or intertwiners(source, source) != 1:
        raise ValueError("extra endomorphism criterion failed")
    if intertwiners(source, iso) != 1 or intertwiners(source, alt) != 0:
        raise ValueError("residual pair criterion failed")
    if algebra([(t, t)]) != 2 or algebra(list(zip(source, iso))) != 4:
        raise ValueError("tied graph not detected")
    if algebra(list(zip(source, alt))) != 8:
        raise ValueError("inequivalent modules did not separate")
    graph = ID.col_join(t)
    if rank(graph.row_join(Matrix.diag(INV, INV)*graph)) != 4:
        raise ValueError("common Tate action unexpectedly preserved the internal graph")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
    print("PASS: one-copy nonsplit image, internal graph, tied and separated pairs")
