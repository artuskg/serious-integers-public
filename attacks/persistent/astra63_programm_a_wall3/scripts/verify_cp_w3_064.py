#!/usr/bin/env python3
"""Wild affine cocycles by group words, without using Lie logarithms."""
import argparse
from collections import deque
import numpy as np

P = 11
I = np.eye(4, dtype=np.int64)


def reduce_mod(mat):
    mat = mat.copy() % P
    piv = []
    for j in range(mat.shape[1]):
        i = len(piv)
        hits = np.flatnonzero(mat[i:, j])
        if not hits.size:
            continue
        k = i + hits[0]
        mat[[i, k]] = mat[[k, i]]
        mat[i] = mat[i]*pow(int(mat[i, j]), -1, P) % P
        coeff = mat[:, j].copy()
        coeff[i] = 0
        mat = (mat-coeff[:, None]*mat[i]) % P
        piv.append(j)
    return mat, piv


def left_kernel(mat):
    echelon, piv = reduce_mod(mat.T)
    free = [i for i in range(4) if i not in piv]
    basis = I[free].copy()
    basis[:, piv] = -echelon[:len(piv), free].T % P
    return basis


def solve():
    # exp(E12+E23+E34) and 1+E13-E24, given directly.
    x = np.array([[1, 1, 6, 2], [0, 1, 1, 6], [0, 0, 1, 1], [0, 0, 0, 1]])
    y = I.copy()
    y[0, 2], y[1, 3] = 1, 10
    words = {I.tobytes(): np.zeros((4, 8), dtype=np.int64)}
    queue, rels = deque([I]), []
    while queue:
        g = queue.popleft()
        b = words[g.tobytes()]
        test = left_kernel(g-I)
        if test.size:
            rels.append(test@b)
        for j, gen in enumerate((x, y)):
            key = (g@gen % P).tobytes()
            cand = b.copy()
            cand[:, 4*j:4*j+4] += g
            if key in words:
                diff = (cand-words[key]) % P
                if np.any(diff):
                    rels.append(diff)
            else:
                words[key] = cand % P
                queue.append(g@gen % P)
    if len(words) != P**3 or not np.any(np.linalg.matrix_power(x-I, 3) % P):
        raise ValueError("missing the long wild filtration")
    base = np.vstack(rels)
    for twist, expected in [(0, (2, 1)), (1, (0, 0))]:
        wt = [i+twist for i in (3, 2, 1, 0)]
        t = np.diag([pow(2, i, P) for i in wt])
        tinv = np.diag([pow(2, -i, P) for i in wt])
        conjugation = [words[(t@s@tinv % P).tobytes()] - t@words[s.tobytes()]
                       for s in (x, y)]
        _, pivot = reduce_mod(np.vstack([base]+conjugation))
        fixed = I[:, [i for i, a in enumerate(wt) if not a]]
        _, inner = reduce_mod(np.vstack([(s-I)@fixed for s in (x, y)]))
        if (8-len(pivot), len(inner)) != expected:
            raise ValueError("wrong normalized cyclic or coboundary space")
    print("PASS: nonabelian wild group, scalar twist removes the cyclic defect")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    solve()
