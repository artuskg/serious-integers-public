#!/usr/bin/env python3
"""Minimize actual mod-eight symplectic stabilizers on a surface."""
from itertools import product
from sys import argv

import numpy as np


def spaces():
    basis = {frozenset([0]):()}
    for i in range(1,16):
        for span,v in list(basis.items()):
            if i not in span:
                basis.setdefault(span.union(i^x for x in span),v+(i,))
    return list(basis.values())


def mask(condition):
    return int.from_bytes(np.packbits(condition,bitorder="little").tobytes(),"little")


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    I = np.eye(4,dtype=np.int64)
    J = np.triu(np.ones_like(I),1)
    J = J-J.T
    base = [I]
    for v in J%2:
        shear = I+2*np.outer(v,J@v)
        base += [g@shear%8 for g in base]
    i,j = np.triu_indices(4)
    S = np.zeros((1024,4,4),dtype=np.int64)
    S[:,i,j] = S[:,j,i] = np.array(list(product(range(2),repeat=10)))
    G = (np.array(base)[:,None] + 4*(J@S)[None]).reshape(-1,4,4)%8
    if not np.all((G.transpose(0,2,1)@J@G-J)%8==0):
        raise RuntimeError("bad symplectic lift")
    Y = (G-I)//2
    V = np.array([[(k>>r)&1 for r in range(4)] for k in range(16)])
    left = {k:mask(np.all((v@Y)%2==0,axis=1)) for k,v in enumerate(V)}
    right = {k:mask(np.all((Y@v)%2==0,axis=1)) for k,v in enumerate(V)}
    both = {(i,j):mask(((u@Y)@v)%4==0)
            for i,u in enumerate(V) for j,v in enumerate(V) if i*j}
    best = {}
    for U,W in product(spaces(),repeat=2):
        possible = (1<<len(G))-1
        for u in U:
            possible &= left[u]
        for w in W:
            possible &= right[w]
        for u,w in product(U,W):
            possible &= both[u,w]
        r = 4+len(U)+len(W)
        cost = len(G)//possible.bit_count()
        best[r] = min(best.get(r,cost),cost)
    if [best[r] for r in range(4,13)]!=[1,2,4,8,16,256,512,8192,16384]:
        raise RuntimeError(f"unexpected stabilizer minima {best}")
    if not (729**10>3*640**10 and (25*625)**10<5*(24*624)**10):
        raise RuntimeError("odd correction does not stop after three")
    print("The level-eight surface enumeration recovers the intermediate "
          "dyadic indices and the change of slope after length eight.")


if __name__=="__main__":
    main()
