#!/usr/bin/env python3
"""Count fixing lifts modulo eight for the shifted discriminant lattices."""
from itertools import combinations
from sys import argv

import numpy as np
from sympy import factorint


def codes(E):
    i,j = np.triu_indices(4,1)
    return (E[:,i,j]%2)@(1<<np.arange(6))


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    support = [{p for p,a in factorint(b-c).items() if p!=2 and a%2}
               for c,b in combinations((1,4,11,30),2)]
    if len(set().union(*support))!=6 or any(len(x)!=1 for x in support):
        raise RuntimeError("missing independent rational characters")
    J = np.kron(np.eye(2,dtype=int),np.array([[0,1],[-1,0]]))
    R = ((np.arange(65536)[:,None]>>np.arange(16))&1).reshape(-1,4,4)
    Y = R.transpose(0,2,1)@J+J@R
    linear = codes(Y)
    sizes = []
    for k in range(5):
        s,ep = divmod(k,2)
        a,b = s//2,(s+1)//2
        lower = np.array([1,a+1,1,b+1])
        upper = np.array([a+ep,0,b,0])
        demand = lower[:,None]+upper
        if demand.max()>3:
            raise RuntimeError("precision exhausted")
        B = np.bincount(linear[(R*(demand>=3)).sum(axis=(1,2))==0],minlength=64)
        row = []
        for mu in (1,3,5,7):
            ok = (linear==codes(((mu-1)//2*J)[None])[0]) & ((R*(demand>=2)).sum(axis=(1,2))==0)
            G = np.eye(4,dtype=int)+2*R[ok]
            err = G.transpose(0,2,1)@J@G-mu*J
            row.append(int(B[codes(err//4)].sum()))
        sizes.append(row)
    if [sum(sizes[0])//sum(s) for s in sizes]!=[1,16,64,1024,2048]:
        raise RuntimeError("wrong shifted lattice indices")
    if [sum(t*t for t in sizes[0])//sum(t*t for t in row) for row in sizes]!=[1,256,2048,524288,2097152]:
        raise RuntimeError("the multiplier has not been shared between two slots")
    if any(row[1] or row[3] for row in sizes[2:]):
        raise RuntimeError("the forced fourth root is absent")
    print("The shifted surface lattices attain the predicted indices, "
          "including one shared multiplier cost on two copies of the group.")


if __name__=="__main__":
    main()
