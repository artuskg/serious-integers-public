#!/usr/bin/env python3
"""Mixed free and graph directions in a sheared multiplicity basis."""
import argparse
from sympy import Matrix, Rational, eye, diag, kronecker_product, zeros


def integral(matrix):
    return all(x.q == 1 for x in matrix)


def test():
    p = 257
    u = Matrix([[2, 3], [1, 2]])
    j = Matrix([[0, 1], [-1, 0]])
    mate = diag(1, -1)
    pure, tied = u[:, 0], u[:, 1]
    mix = diag(kronecker_product(u, eye(2)), eye(2))
    lattice = eye(6)
    lattice[4:, 2:4] = mate
    lattice[4:, 4:] = p*eye(2)
    lattice = mix*lattice
    n = u.inv().T*Matrix([[5*p, p], [p, 127]])*u.inv()
    pairing = diag(kronecker_product(n, j), 127*j)/p
    if not integral(lattice.T*pairing*lattice):
        raise ValueError("polarization does not descend")
    toric = Matrix([3, 7])

    def preimage(vector, other=zeros(2, 1)):
        column = kronecker_product(vector, toric).col_join(other)
        return lattice.inv()*column

    if not integral(preimage(pure)) or integral(preimage(tied)):
        raise ValueError("pure inertia test failed")
    if not integral(preimage(tied, mate*toric)):
        raise ValueError("nonisolated inertia must defeat the pure test")
    if not integral(n*pure/p) or integral(n*tied/p):
        raise ValueError("matrix failed to detect the coupled phase")
    # Two lifted projected coordinates have initially nonzero residues.
    phases = pure + p*Matrix([5, -9])
    if any(x % p == 0 for x in phases) or not integral(n*phases/p):
        raise ValueError("shear or phase clearing absent")
    # The second minimum after exact binary reduction exceeds the cut.
    y, z = tied, pure-2*tied
    short, cross, long = (y.T*n*y)[0], (y.T*n*z)[0], (z.T*n*z)[0]
    if not (2*abs(cross) <= short <= 2*p < long):
        raise ValueError("Minkowski cut did not separate the two directions")
    row = Matrix([[y[1], -y[0]]])
    if not (0 < (row*n.inv()*row.T)[0] < Rational(2, p)):
        raise ValueError("missing cheap dual row")
    if (y.T*n).col_join(row).det() == 0:
        raise ValueError("combined rows miss a direction")
    # The phase annihilator has index p, while n has determinant of order one.
    phases_basis = u.inv().T*diag(p, 1)
    if abs(phases_basis.det()) != p or not integral(phases_basis.T*phases/p):
        raise ValueError("incorrect annihilator lattice")
    if n.det() % p or not n.det() % (p*p):
        raise ValueError("phase rank did not give the sharp determinant divisor")
    # An oblique height form of minimum five on that sublattice.
    gram = phases_basis.inv().T*Matrix([[5, 2], [2, 7]])*phases_basis.inv()
    if (n*gram).trace()**2 * p < 25:
        raise ValueError("rank-two mixed estimate failed")
    cheap = eye(2)/p**2
    if (n*cheap).trace()**2 * p >= 25 or (phases_basis.T*cheap*phases_basis)[1, 1] >= 5:
        raise ValueError("omitting the annihilator restriction must break the estimate")
    # A reducible action can preserve one toric line in the residual lattice.
    line = diag(1, p)
    transvection = Matrix([[1, 1], [0, 1]])
    if not integral(line.T*j*line/p) or not integral(line.inv()*transvection*line):
        raise ValueError("failed reducible countermodel")
    print("PASS: isolated phases clear, common graph phases survive, mixed rows separate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    test()
