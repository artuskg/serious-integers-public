#!/usr/bin/env python3
"""A noncommutative positivity and denominator witness in (-1,-2)."""
from math import lcm
from sys import argv
from sympy import Matrix, diag, eye, zeros, Rational as Q

def conjugate(a):
    return (a[0], -a[1], -a[2], -a[3])


def mul(a, b):
    s, x, y, z = a
    t, u, v, w = b
    return (s*t-x*u-2*y*v-2*z*w, s*u+x*t+2*y*w-2*z*v,
            s*v+y*t+z*u-x*w, s*w+z*t+x*v-y*u)


def act(a, v, reverse=False):
    out = []
    for start in (0, 4):
        b = v[start:start+4]
        out.extend(mul(b, a) if reverse else mul(a, b))
    return Matrix(out)


def casimir(y, z, reverse=False):
    out = zeros(8)
    for e, d in zip(eye(4).columnspace(), (4, 4, 8, 8)):
        for v, w in zip(y,z):
            out += act(e, v, reverse)*act(e, w, reverse).T/d
    return out


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    u = Matrix([1,0,0,0,0,0,0,0])
    v = Matrix([0,0,0,0,0,1,0,0])
    gram = diag(1,1,2,2,1,1,2,2)
    n = 5
    c = (0,0,2,0)
    y = [u-act(c,v)/n, v/n]
    z = [u, act(conjugate(c),u)+v]
    tensor = casimir(y,z)
    if not tensor.is_symmetric() or not tensor.is_positive_definite:
        raise RuntimeError("averaging lost positivity")
    if (gram*tensor).trace() != Q(6,5) or tensor.det() != Q(1,655360000):
        raise RuntimeError("wrong metric trace or determinant")
    if lcm(*(int(a.q) for a in tensor)) != 40:
        raise RuntimeError("the predicted full denominator was not attained")
    wrong = casimir(y,z,reverse=True)
    symmetric = (wrong + wrong.T)/2
    if symmetric[:5,:5].det() != -Q(3,102400):
        raise RuntimeError("right multiplication no longer refuted")
    print("The left-action tensor is positive with denominator forty. "
          "The wrong action gives a negative principal minor.")


if __name__ == "__main__":
    main()
