#!/usr/bin/env python3
"""Independent Gaussian-integer Smith calculation for the two dyadic charts."""
import argparse
from sympy import Matrix, ZZ, zeros
from sympy.matrices.normalforms import smith_normal_form


def chart_matrix(m, omit_vertical=False):
    # Coefficients of f(x)+y*g(x), absorbing sqrt(U) in g.
    # Multiplication by i is represented over the two-element Z-basis.
    n = m+1+max(0, m-2)
    rows = []
    def insert(block):
        rows.extend(block.tolist())
    for reciprocal in (False, True):
        poly = zeros(2*(m+1), 2*n)
        vert = zeros(2*max(0, m-2), 2*n)
        for j in range(m+1):
            degree = m-j if reciprocal else j
            for k in (0, 1):
                poly[2*degree+k, 2*j+k] = 2**degree
        for j in range(m-2):
            degree = m-3-j if reciprocal else j
            col = 2*(m+1+j)
            for k in (0, 1):
                vert[2*degree+k, col+k] = 4*2**degree
                target = (1-k) if reciprocal else k
                sign = -1 if reciprocal and k else 1
                poly[2*(degree+1)+target, col+k] = sign*2**(degree+1)
        insert(poly)
        if not omit_vertical:
            insert(vert)
    return Matrix(rows)


def index_from_charts(m, omit_vertical=False):
    n = m+1+max(0, m-2)
    mat = smith_normal_form(chart_matrix(m, omit_vertical), domain=ZZ)
    elementary = [abs(int(mat[j, j])) for j in range(2*n)]
    if 0 in elementary:
        return None
    return [int((k & -k).bit_length()-1) for k in elementary]


def verify_reductions():
    # All unit residues in F_8; compute the trace and the two chart fibres
    # independently of the elliptic change of variable.
    def mul(a, b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            a = (a << 1) ^ (11 if a & 4 else 0)
            b >>= 1
        return z
    F = range(8)
    for r in range(1, 8):
        def count(k):
            return 1+sum((mul(y, y) ^ mul(t, y)) == (r ^ k(t)) for t in F for y in F)
        n = count(lambda t: mul(mul(t, t), mul(t, t)))
        other = count(lambda t: mul(t, mul(t, t)))
        if n != other or n % 2 or abs(9-n) > 5:
            raise ValueError("wrong ordinary elliptic reduction")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    verify_reductions()
    indices = {}
    for m in (1, 2, 3, 4, 5, 8, 11, 16):
        indices[m] = got = index_from_charts(m)
        want = 0 if m == 1 else m*(m+1)//2-2
        if got is None or sum(got) != 2*want:
            raise ValueError(("Smith index", m, got))
    if index_from_charts(5, omit_vertical=True) == indices[5]:
        raise ValueError("the independent residue-function constraint disappeared")
    mat = chart_matrix(3)
    bare = mat[:, 8]
    corrected = bare-mat[:, 2]-mat[:, 5]
    if all(v % 4 == 0 for v in bare) or any(v % 4 for v in corrected):
        raise ValueError("the missing shear should fail on the actual cubic section")
    print("The two residue charts give ordinary components. The full Gaussian Smith lattice has the predicted determinant and detects the shear.")


if __name__ == "__main__":
    main()
