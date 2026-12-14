#!/usr/bin/env python3
"""A simple middle tame factor with a full symplectic unipotent radical."""
import argparse
import numpy as np

P = 7
I = np.eye(2, dtype=np.int64)
J = np.array([[0, 1], [-1, 0]])
T = np.array([[0, -3], [1, 1]])
Z = np.zeros_like(I)


def rank(rows):
    a = np.asarray(rows, dtype=np.int64) % P
    r = 0
    for j in range(a.shape[1]):
        hits = np.flatnonzero(a[r:, j])
        if not hits.size:
            continue
        k = r + hits[0]
        a[[r, k]] = a[[k, r]]
        a[r] = a[r]*pow(int(a[r, j]), -1, P) % P
        c = a[:, j].copy()
        c[r] = 0
        a = (a-c[:, None]*a[r]) % P
        r += 1
    return r


def unipotent(u):
    return np.block([[I, u.T@J, 4*u.T@J@u], [Z, I, u], [Z, Z, I]]) % P


def test():
    if any(rank(T-i*I) != 2 for i in range(P)):
        raise ValueError("tame middle is reducible")
    columns = np.eye(4, dtype=np.int64).reshape(4, 2, 2)
    equations = []
    # Unknown entries of a map from the four-dimensional arrow space to W.
    for u in columns:
        equations.extend(np.kron(I, (T@u).flatten())-np.kron(T, u.flatten()))
        for y in [np.array([1, t]) for t in range(P)]+[np.array([0, 1])]:
            if not np.any(y@u % P):
                equations.append(np.kron(y, u.flatten()))
    if 8-rank(equations) != 2:
        raise ValueError("tame and range conditions missed a noninner arrow map")
    omega = np.block([[Z, Z, I], [Z, J, Z], [-I, Z, Z]])
    center = []
    for i, u in enumerate(columns):
        a = unipotent(u)
        if np.any((a.T@omega@a-omega) % P):
            raise ValueError("not a symplectic radical")
        for v in columns[:i]:
            comm = a@unipotent(v)@unipotent(-u)@unipotent(-v) % P
            center.append(comm[:2, 4:].flatten())
    if rank(center) != 3:
        raise ValueError("bracket failed to fill the symmetric center")
    # Multiplying actual group elements introduces an extra skew component.
    product = unipotent(columns[0])@unipotent(columns[3]) % P
    corner = product[:2, 4:]
    sym = 4*(corner+corner.T) % P
    if not np.array_equal(sym, 4*np.array([[0, 1], [1, 0]])) or rank(corner) != 1:
        raise ValueError("symmetric projection did not recover the logarithmic term")
    print("PASS: inner arrow map forced, full center generated, skew term detected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    test()
