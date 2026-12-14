#!/usr/bin/env python3
"""Genus two at three: independent plane orbits and the derived image."""
from itertools import product
from sys import argv

import numpy as np


J = np.kron(np.eye(2,dtype=int),np.array([[0,1],[-1,0]]))
I = np.eye(4,dtype=int)


def group(generators):
    step = np.array(generators)
    seen = {I.tobytes()}
    queue = [I]
    for a in queue:
        for b in (step@a)%3:
            key = b.tobytes()
            if key not in seen:
                seen.add(key)
                queue.append(b.copy())
    return np.array(queue)


def shear(v):
    return (I+np.outer(v,v)@J)%3


def inverse(m):
    return (-J@m.T@J)%3


def span(orbit):
    rows = orbit.copy()
    rank = 0
    for j in range(4):
        nz = np.flatnonzero(rows[rank:,j])
        if not len(nz):
            continue
        pivot = int(nz[0])+rank
        rows[[rank,pivot]] = rows[[pivot,rank]]
        rows[rank] *= rows[rank,j]
        rows[rank+1:] = (rows[rank+1:]-rows[rank+1:,j,None]*rows[rank])%3
        rank += 1
    return rank


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    # A connected chain of transvection directions, with a mixed direction.
    directions = [I[0],I[1],I[0]+I[2],I[3]]
    u = list(map(shear,directions))
    comm = [a@b@inverse(a)@inverse(b)%3 for a,b in zip(u,u[1:])]
    derived = group([g@c@inverse(g)%3 for g,c in product([I]+u,comm)])
    if len(derived) != 51840:
        raise RuntimeError(f"derived subgroup has order {len(derived)}")
    imprimitive = group([shear(I[0]),shear(I[1]),I[[2,3,0,1]]])
    if len(imprimitive) != 1152:
        raise RuntimeError("unexpected two-plane image")
    vectors = {tuple(v) for v in product(range(3),repeat=4) if any(v)}
    sizes = []
    while vectors:
        v = next(iter(vectors))
        orbit = np.unique(imprimitive@np.array(v)%3,axis=0)
        if span(orbit)!=4:
            raise RuntimeError("imprimitive example became reducible")
        sizes.append(len(orbit))
        vectors -= set(map(tuple,orbit))
    if sorted(sizes)!=[16,64]:
        raise RuntimeError("lost the decomposition of the nonzero vectors")
    print("Mixed commutators give Sp4 over three. The imprimitive "
          "subgroup is irreducible with two nonzero vector orbits.")


if __name__ == "__main__":
    main()
