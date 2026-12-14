#!/usr/bin/env python3
"""Enumerate lifted symplectic frames at composite level for lattice pairs."""
from collections import deque
from itertools import product
from sys import argv

import numpy as np


def frames():
    J = np.kron(np.eye(2,dtype=int),np.array([[0,1],[-1,0]]))
    I = np.eye(4,dtype=int)
    generators = [I+np.outer(v,v)@J for v in product(range(2),repeat=4) if any(v)]
    seen = {(I%2).tobytes()}
    work = deque([I])
    lifts = []
    while work:
        h = work.popleft()
        lifts.append(h)
        for t in generators:
            x = h@t % 4
            key = (x%2).tobytes()
            if key not in seen:
                work.append(x)
                seen.add(key)
    if len(lifts) != 720:
        raise RuntimeError("residual frames missing")
    A = np.zeros((1024,4,4),dtype=int)
    rows,cols = np.triu_indices(4)
    A[:,rows,cols] = np.array(list(product(range(2),repeat=10)))
    A[:,cols,rows] = A[:,rows,cols]
    return np.array(lifts,dtype=np.int16),(I+2*J@A).astype(np.int16)


def count(L,U,frames):
    left,right = frames
    Q = 2**(np.array(L)[:,None]+np.array(U)[None,:])
    I = np.eye(4,dtype=np.int16)
    # First discard entire fibres by their residual action.
    possible = np.all((left-I)%np.minimum(2,Q) == 0,axis=(1,2))
    h = left[possible,None,:,:]@right
    def survivors(k):
        return np.count_nonzero(np.all((h*np.array([1,k,1,k])-I)%Q==0,
                                         axis=(-1,-2)))
    return (survivors(1),survivors(3))


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    data = frames()
    cases = {"0100/1000":(24576,24576), "0000/1100":(6144,6144),
             "0000/1010":(8192,8192), "1100/0010":(512,512),
             "1010/1010":(64,64), "0111/1010":(64,64),
             "1110/0011":(16,16), "0111/1111":(2,0)}
    for pattern,expected in cases.items():
        L,U = [list(map(int,s)) for s in pattern.split("/")]
        a = [L[i^1]-U[i] for i in range(4)]
        r = sum(L)+sum(U)
        w = sum(abs(a[i]-a[j]) for i in range(4) for j in range(i))
        actual = count(L,U,data)
        if actual != expected:
            raise RuntimeError(f"frame count mismatch at {pattern}")
        if actual[0]*(1 << ((5*r+w)//2)) > 4**10:
            raise RuntimeError("column volume bound fails")
    print("The balanced plane has lower index than either source plane. "
          "The last flag excludes multiplier three.")


if __name__ == "__main__":
    main()
