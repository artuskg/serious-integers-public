#!/usr/bin/env python3
"""Alternating forms, invariant torsion and exact projection denominators."""
import argparse

from sympy import Matrix, diag, eye, zeros, ZZ
from sympy.matrices.normalforms import smith_normal_form


def elementary(a):
    return tuple(abs(int(z)) for z in smith_normal_form(a, domain=ZZ).diagonal())


def model(p):
    ident = eye(2)
    j = Matrix([[0, 1], [-1, 0]])
    phi = diag(1, -1)
    gram = diag(j, j)/p

    def graph(h):
        return ident.row_join(zeros(2)).col_join(h.row_join(p*ident))

    lattice = graph(phi)
    if elementary(lattice) != (1, 1, p, p):
        raise ValueError("wrong graph quotient")
    form = lattice.T*gram*lattice
    if elementary(form) != (1, 1, 1, 1):
        raise ValueError("no principal descended alternating form")
    if all(z.q == 1 for z in graph(ident).T*gram*graph(ident)):
        raise ValueError("symplectic graph incorrectly admitted")
    section = lattice.inv()[:, :2]
    if all(z.q == 1 for z in section):
        raise ValueError("lost projection denominator")
    lift = p*section
    if elementary(lift.T*form*lift) != (p, p):
        raise ValueError("incorrect polarization divisibility")
    u, v = ident+Matrix([[0, 1], [0, 0]]), ident+Matrix([[0, 0], [1, 0]])
    coupled = [diag(g, phi*g*phi) for g in (u, v)]
    coupled.append(diag(u**p, ident))
    action = Matrix.vstack(*(lattice.inv()*g*lattice-eye(4) for g in coupled))
    if any(z.q != 1 for z in action) or elementary(action) != (1, 1, 1, 1):
        raise ValueError("spurious invariant torsion on graph lattice")
    restricted = Matrix.vstack(*(lattice.inv()*g**6*lattice-eye(4) for g in coupled))
    if elementary(restricted) != (6, 6, 6, 6):
        raise ValueError("missed invariants upon restriction")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    model(257)
    print("PASS: sharp polarization denominator and torsion change on a graph lattice")
