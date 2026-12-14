#!/usr/bin/env python3
"""A Frobenius menu, permutation cancellation and the nonabelian level-four test."""
from itertools import combinations
from math import prod
from sys import argv

import numpy as np


def leg(v,p):
    e=pow(v%p,(p-1)//2,p)
    if not e:
        raise ValueError("zero square class")
    return int(e!=1)


def menu(common=False):
    p=65537
    A=(1,2,3,4)
    Z=(3475,5989,32914,4593,4528,9054,259,10397,29340,12491)
    for z in Z:
        if any(leg(z-a,p) for a in A):
            raise ValueError("moving sign")
        data=[]
        for j in (1,2):
            x=1-6*j*j*z*z*(1+(1 if common else j)*z)
            if leg((x-z)*prod(x-a for a in A),p):
                raise ValueError("no point on the required fibre")
            data.extend(leg(x-a,p) for a in A)
        yield sum(e<<i for i,e in enumerate(data))


def mul(a,b):
    p,u=a
    q,v=b
    return (p[q],v^u[q])


def inv(a):
    p,u=a
    q=p.argsort()
    return (q,u[q])


def comm(a,b):
    return mul(mul(a,b),mul(inv(a),inv(b)))


def rank(B):
    basis={}
    for a in B:
        v=int.from_bytes(np.packbits(a%2).tobytes(),"little")
        while v:
            k=v.bit_length()
            if k not in basis:
                basis[k]=v
                break
            v^=basis[k]
    return len(basis)


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    words=list(menu())
    if words!=[0,0,1,2,4,8,16,32,64,128]:
        raise RuntimeError("missing Kummer coordinate")
    try:
        if list(menu(True))==words:
            raise RuntimeError("shared cubic direction undetected")
    except ValueError:
        pass
    # Frobenius fixes the three selected slots but moves two others.
    f=(np.array([0,1,2,4,3]),np.array([0,words[4],0,73,166]))
    t=(np.array([1,0,2,3,4]),np.array([15,3,61,91,7]))
    u=(np.array([2,1,0,3,4]),np.array([8,1,52,235,90]))
    h=comm(t,f)
    if not h[1][3] or list(comm(u,h)[1])!=[4,0,4,0,0]:
        raise RuntimeError("interference on other slots was not removed")
    J=np.ones((4,4),int)-np.eye(4,dtype=int)
    # T_a are the coordinate vectors, v_a are the columns of J.
    X=[]
    for i,j in combinations(range(5),2):
        for v in J:
            B=np.zeros((5,4,4),int)
            B[[i,j]]=np.outer(v,v@J)%2
            X.append(B)
    span=[B+B@B for B in X]
    span.extend(B@D-D@B for B,D in combinations(X,2))
    if rank(span)!=46:
        raise RuntimeError("wrong parity defect in the Frattini layer")
    translations=[]
    for i,j in combinations(range(5),2):
        for v in np.eye(4,dtype=int):
            w=np.zeros((5,4,1),int)
            w[[i,j],:,0]=v
            translations.extend(B@w for B in X)
    if rank(translations)!=20:
        raise RuntimeError("even translations failed to separate")
    print("The paired residues isolate both half-point systems. The congruence "
          "calculation detects the diagonal defect and separates deeper translations.")


if __name__=="__main__":
    main()
