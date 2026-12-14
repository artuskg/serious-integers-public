#!/usr/bin/env python3
"""Minimize field indices over every pair of binary subspaces in a surface."""
from collections import defaultdict
from itertools import product
from sys import argv

import numpy as np


def subspaces():
    seen = {frozenset([0]): ()}
    for x in range(1,16):
        for old,basis in list(seen.items()):
            if x not in old:
                new = old.union(y^x for y in old)
                seen.setdefault(new,basis+(x,))
    return list(seen.values())


def count(equations):
    # Variable bits 1..16 with bit zero the constant term.
    pivots = {}
    for e in equations:
        while e:
            if e == 1:
                return 0
            if e.bit_length() not in pivots:
                pivots[e.bit_length()] = e
                break
            e ^= pivots[e.bit_length()]
    return 1 << (16-len(pivots))


def bits(m):
    return sum(int(x%2) << (i+1) for i,x in enumerate(m.flat))


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    V = np.array(list(product(range(2),repeat=4)))
    J = np.kron(np.eye(2,dtype=int),np.array([[0,1],[-1,0]]))
    B = V@J@V.T%2
    spaces = subspaces()
    totals = defaultdict(lambda:[0,0])
    for a,b in zip(*np.where(B)):
        orth = np.where((B[a]+B[b])==0)[0]
        for c,d in product(orth,repeat=2):
            if not B[c,d]:
                continue
            g = V[[a,b,c,d]].T
            # All lifts are g+2Y. Linearize the similitude equation for Y.
            h = g.T@J
            err = (h@g-J)//2
            equations = [[],[]]
            for i in range(4):
                for j in range(i+1,4):
                    m = np.zeros((4,4),dtype=int)
                    m[:,j],m[:,i] = h[i,:],h[j,:]
                    val = bits(m)
                    equations[0].append(val | int(err[i,j]%2))
                    equations[1].append(val | int((err[i,j]-J[i,j])%2))
            delta = g-np.eye(4,dtype=int)
            def fixed(matrix):
                ok = np.all((matrix@V.T)%2 == 0,axis=0)
                return [s for s in spaces if all(ok[i] for i in s)]
            for U,W in product(fixed(delta.T),fixed(delta)):
                # U annihilates the lower lattice mod two.
                # W specifies the extra halves in the upper lattice.
                extra = [bits(np.outer(V[u],V[w])) |
                         int((V[u]@delta@V[w]//2)%2) for u,w in product(U,W)]
                for k,eq in enumerate(equations):
                    totals[U,W][k] += count(eq+extra)
    best = {}
    for (U,W),values in totals.items():
        r = len(U)+len(W)
        p = (720*1024//values[0],720*2048//sum(values))
        best[r] = tuple(map(min,zip(p,best.get(r,p))))
    expected = [(1,1),(15,15),(30,30),(360,360),(720,720),(11520,11520),
                (23040,46080),(368640,737280),(737280,1474560)]
    if len(totals) != 67**2 or sorted(best.items()) != list(enumerate(expected)):
        raise RuntimeError(f"missing pair or unexpected minimum {best}")
    for r,pair in enumerate(expected):
        if not any(len(U)+len(W) == r and vals[0]*pair[0] == 720*1024 and
                   sum(vals)*pair[1] == 720*2048
                   for (U,W),vals in totals.items()):
            raise RuntimeError("separate minima lack a simultaneous witness")
    print("The same lattice pairs attain the two minimum indices. "
          "The first extra multiplier cost occurs at length six.")


if __name__ == "__main__":
    main()
