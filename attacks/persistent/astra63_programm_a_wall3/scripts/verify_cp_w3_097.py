#!/usr/bin/env python3
"""Test the ramified order against all possibly improving tree vertices."""
from itertools import product
from sys import argv

from sympy import Matrix, diag, zeros
from sympy.matrices.normalforms import hermite_normal_form


def test(p, s):
    q = p**s
    e = q//p
    basis = [Matrix([[1,0],[0,1]]), Matrix([[0,1],[p,0]]),
             Matrix([[0,0],[q,0]]), Matrix([[e,0],[0,0]])]
    lattice = Matrix.hstack(*(x.reshape(4,1) for x in basis))
    R = lattice.inv()
    P = diag(1,p)/q
    J = zeros(2).row_join(P).col_join((-P).row_join(zeros(2)))
    G = lattice.T*J*lattice
    if not all(x.is_Integer for x in G) or G.det() != 1:
        raise RuntimeError("nonintegral or nonprincipal alternating form")

    units = [Matrix.eye(4)[:,j].reshape(2,2) for j in range(4)]

    def can_improve(T):
        inverse = T.inv()
        return all(x.is_Integer for unit in units
                   for x in R*(e*T*unit*inverse).reshape(4,1))

    if can_improve(Matrix.eye(2)):
        raise RuntimeError("wrong initial conductor")
    for level in range(1,s):
        step = p**level
        vertices = [Matrix([[1,0],[u,step]]) for u in range(step)]
        vertices += [Matrix([[u,step],[1,0]]) for u in range(0,step,p)]
        if any(can_improve(T) for T in vertices):
            raise RuntimeError(f"smaller conductor at depth {level}")
    # Enumerate the two lattices of row coefficients independently.
    costs = []
    for T in [Matrix.eye(2),diag(1,p)]:
        inv = T.inv()
        rows = Matrix.vstack(*(inv*x for x in basis))
        W = hermite_normal_form(Matrix((p*rows).T.tolist()))/p
        form = W.T*P*W*T.det()
        costs.append([1/form[i,i] for i in range(2)])
    if costs != [[q,e],[e,q]]:
        raise RuntimeError(f"support costs differ {costs}")
    group = sum(1 for a,b,j in product(range(q),range(q),range(p))
                if (a*(a+e*j)-p*b*b-1) % q == 0)
    return p**(3*s-2)*(p*p-1), group


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    for p, expected in [(2,24), (3,108), (5,1500)]:
        total, subgroup = test(p, 3)
        if expected*subgroup != total:
            raise RuntimeError(f"wrong order stabilizer at {p}")
    print("The conductor cannot decrease. The two adjacent vertices "
          "exchange the costly direction on a unimodular alternating lattice.")


if __name__ == "__main__":
    main()
