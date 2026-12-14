#!/usr/bin/env python3
"""Exact projected height, saturated kernels and a nonprimitive rank-one tuple."""
import argparse
from itertools import combinations
from sympy import Matrix, diag, Rational, eye
from sympy.matrices.normalforms import hermite_normal_form


def projection_test():
    a = Matrix([[6, 10, 15]])
    k = Matrix([[5, 0], [-3, 3], [0, -2]])
    lift = Matrix([1, 1, -1])
    if hermite_normal_form(a) != Matrix([[1]]) or a*lift != Matrix([1]):
        raise ValueError("primitive image missing")
    if any(hermite_normal_form(a[:, pair])[0] == 1
           for pair in combinations(range(3), 2)):
        raise ValueError("one of the generating pairs was primitive")
    if (a*k).is_zero_matrix is not True or abs(k.row_join(lift).det()) != 1:
        raise ValueError("kernel saturation")
    h = 257**4
    layer = Matrix([[1, 2, 3], [0, 1, 4], [0, 0, 1]])
    metric = diag(3, 5, 7)
    base = layer.T*metric*layer
    gram = base + h*a.T*a
    schur = Rational(gram.det(), (k.T*gram*k).det())
    # Solve the constrained minimum in the independent ambient coordinates.
    row = a*layer.inv()
    expected = h + 1/(row*metric.inv()*row.T)[0]
    if schur != expected or not h < schur < h+1:
        raise ValueError("Schur complement fails the independent minimum")
    if (lift.T*gram*lift)[0] <= schur or min(gram.diagonal()) <= 35*schur:
        raise ValueError("displayed lifts failed to expose the loss")
    wrong = Matrix.hstack(Matrix([10, -6, 0]), Matrix([15, 0, -6]))
    if (a*wrong).is_zero_matrix is not True:
        raise ValueError("bad kernel fixture")
    if gram.det() >= h*(wrong.T*gram*wrong).det():
        raise ValueError("unsaturated generators did not invalidate the bound")
    extension = eye(3) + 4*lift*a
    image = hermite_normal_form(a*extension)
    if image != Matrix([[5]]) or (extension.T*gram*extension).det() != 25*gram.det():
        raise ValueError("index-five image or regulator")
    print("primitive projected cost =", schur, "unsaturated kernel rejected")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    projection_test()


if __name__ == "__main__":
    main()
