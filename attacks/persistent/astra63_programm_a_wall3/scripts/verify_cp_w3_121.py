#!/usr/bin/env python3
"""Test a single congruence on a rank-deficient contraction space."""
from itertools import product
from math import isqrt
from sys import argv

from sympy import Matrix, diag, kronecker_product, nextprime


def quadratic(A,v):
    return int((v.T*A*v)[0])


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    L = Matrix([[2,-1,0],[-1,2,-1],[0,-1,2]])
    M = diag(1,2,3)
    T = 8
    short = [Matrix(v) for v in product(range(-2,3),repeat=3)
             if quadratic(M,Matrix(v))<=T and v>(0,0,0)]
    p = int(nextprime(len(short)))
    a = next(Matrix(u) for u in product(range(p),repeat=3)
             if all(int(v.dot(u))%p for v in short))
    S = [Matrix([[0,1,0],[-1,0,0],[0,0,0]]),Matrix([[0,0,1],[0,0,0],[-1,0,0]]),
         Matrix([[0,0,0],[0,0,1],[0,-1,0]])]
    U = Matrix.hstack(*(s.reshape(9,1) for s in S))
    G = U.T*kronecker_product(L,M)*U
    C = Matrix.hstack(*(s*a for s in S))
    image = {tuple(int(z)%p for z in C*Matrix(v)) for v in product(range(p),repeat=3)}
    if p!=23 or list(a)!=[1,3,5] or len(image)!=529 or G.det()!=416:
        raise RuntimeError("the skew image or its covolume changed")
    B = Matrix.hstack(*(s for s in S))
    if B.rank()!=3:
        raise RuntimeError("multiplicity support no longer full")
    # Enumerate all short coefficients using a dual bound on each coordinate.
    bound = isqrt(int(max(T*z for z in G.inv().diagonal())))
    cosets = set()
    for v in product(range(-bound,bound+1),repeat=3):
        w = Matrix(v)
        if quadratic(G,w)<=T:
            cosets.add(tuple(int(z)%p for z in C*w))
            if any(v) and all(not z%p for z in C*w):
                raise RuntimeError("short skew tensor in the congruence kernel")
    if len(cosets)!=5:
        raise RuntimeError("unexpected short tensor images")
    print("A full three-dimensional support has contraction rank two. "
          "Its alternating lattice has determinant 416 and no short kernel vector.")


if __name__=="__main__":
    main()
