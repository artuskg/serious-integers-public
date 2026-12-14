#!/usr/bin/env python3
"""The dyadic supported matrix ideal and a residual graph obstruction."""
from itertools import combinations, product
from math import gcd
from sys import argv

import numpy as np
from sympy import kronecker_symbol


def rank2(rows):
    base={}
    for r in rows:
        t=int.from_bytes(np.packbits(r%2).tobytes(),"big")
        while t:
            k=t.bit_length()
            if k not in base:
                base[k]=t
                break
            t^=base[k]
    return len(base)


def local():
    J=np.ones((4,4),int)-np.eye(4,dtype=int)
    N=[np.outer(v,v@J)%2 for v in J]
    V=N+[A@B for A,B in product(N,repeat=2) if not np.array_equal(A,B)]
    if rank2(V)!=16 or rank2(V[:-1])==16:
        raise RuntimeError("missing supported direction at four")
    E=np.eye(4,dtype=int)
    R=((np.arange(65536)[:,None]>>np.arange(16))&1).reshape(-1,4,4)
    layers=(J@R+R.transpose(0,2,1)@J)%2
    ok=(layers.sum((1,2))==0)|((layers!=J).sum((1,2))==0)
    if rank2(R[ok])!=11:
        raise RuntimeError("unexpected first-layer span")
    good=set()
    for u in range(1,24):
        if gcd(u,24)!=1:continue
        pair=((u-1)//2*E.T@J)%2
        if all(pair[a,b]==int(kronecker_symbol(a-b,u*u)==-1)
               for a,b in product(range(4),repeat=2) if a!=b):
            good.add(u%8)
    if good!={1,5}:
        raise RuntimeError("wrong scalar support")


def graph():
    # All proper invariant subspaces with both projections onto in two
    # isomorphic natural modules are graphs or hyperplanes.
    V=list(product(range(3),repeat=4))
    R=np.array(V)
    A=np.array([[1,1],[0,1]])
    B=A.T
    def stable(S):
        for H in (A,B):
            for y in S:
                if tuple((np.array(y).reshape(2,2)@H.T%3).flat) not in S:
                    return False
        return True
    planes=set()
    for v,w in combinations(V[1:],2):
        S=frozenset(tuple((i*x+j*y)%3 for x,y in zip(v,w))
                    for i,j in product(range(3),repeat=2))
        if len(S)==9:planes.add(S)
    for v in V[1:]:
        planes.add(frozenset(tuple(x) for x in R[(R@v)%3==0]))
    found={S for S in planes if len({x[:2] for x in S})==9
           and len({x[2:] for x in S})==9 and stable(S)}
    expected={frozenset((x,y,c*x%3,c*y%3) for x,y in product(range(3),repeat=2))
              for c in (1,2)}
    if found!=expected:
        raise RuntimeError("joint image defect under diagonal action")


if __name__=="__main__":
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    local()
    graph()
    print("The genus-two action needs the second matrix layer. Residual "
          "graphs give joint defects despite surjective projections.")
