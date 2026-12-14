#!/usr/bin/env python3
"""A coupled subgroup with a change of row lattice on its kernel."""
from collections import Counter
from itertools import product
from sys import argv

from sympy import Matrix, Rational, diag


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    G = Matrix([[3,1],[1,4]])
    H1 = Matrix([[1,0],[-1,3]])
    # The first coordinate belongs to the index-three elliptic sublattice.
    M = Matrix([[1,0,0],[-1,3,0],[0,1,0],[0,0,1]])
    D = M.T*diag(G,3*G)*M/27
    degree = H1.T*G*H1/3
    kernel = H1.inv()*M[:2,0]
    projected = G.det()*(kernel.T*degree*kernel)[0]/9**3
    if D.det() != Rational(187,2187) or projected != Rational(55,2187):
        raise RuntimeError("wrong volume or projected volume")
    # The nonzero residual is the Schur complement cost of the coupling.
    schur = D[1:,1:]-D[1:,0]*D[0,1:]/D[0,0]-G/9
    if schur != diag(Rational(11,15),0):
        raise RuntimeError("orthogonal projection lost its extra length")
    # 27 D >= identity by Sylvester's test, so this box is exhaustive.
    bound = 27*D-Matrix.eye(3)
    if any(bound[:i,:i].det() <= 0 for i in (1,2,3)):
        raise RuntimeError("unsupported enumeration radius")
    fibres = Counter()
    for coeffs in product(range(-7,8),repeat=3):
        v = Matrix(coeffs)
        if (v.T*D*v)[0] <= 2:
            z = M*v
            if not all(t.is_Integer for t in H1.inv()*z[:2,:]):
                raise RuntimeError("bad row on the smaller representative")
            fibres[tuple(z[2:])] += 1
    if Counter(fibres.values()) != {3:4,4:2,5:4,7:1}:
        raise RuntimeError("incorrect translated fibre distribution")
    if (H1.inv()*Matrix([1,0]))[1].is_Integer:
        raise RuntimeError("failed to detect an inadmissible row")
    print("The projection has a strict volume surplus and fibres of "
          "different sizes. The adjacent row rejects the missing congruence.")


if __name__ == "__main__":
    main()
