#!/usr/bin/env python3
"""Affine inertia on eighth- and third-division coordinates of a surface."""
from itertools import product
from math import gcd,prod
from sys import argv

import numpy as np
from sympy import Matrix, kronecker_symbol


def rank(words):
    W={0}
    for w in words:
        W|={x^w for x in W}
    return len(W).bit_length()-1


def local(n,all_marks=True,naive=False):
    J=np.triu(np.ones((4,4),int),1)
    J-=J.T
    if naive:
        V=np.ones((4,4),int)-np.eye(4,dtype=int)
    else:
        V=np.array(Matrix(J).inv().tolist(),dtype=int)
    T=np.array(list(product(range(n),repeat=4)))
    X=np.array(list(product(range(n),repeat=2)))
    for v in V[:4 if all_marks else 3]:
        N=2*np.outer(v,v@J)
        # Direct fixed point test for a linear lift. Conjugating by a
        # translation gives the extra displacement in its commutator.
        T=T[~np.any((T@N.T)%n,axis=1)]
        for w in N.T:
            X=X[~np.any((X[:,:,None]*w[None,None,:])%n,axis=(1,2))]
    return {tuple(x) for x in X},len(T)


def ordinary(A,radical,a):
    C=[a*prod(a-b for b in A if b!=a) if b==a else a-b for b in A]
    words=[]
    for u in range(1,radical):
        if gcd(u,radical)>1:continue
        words.append(sum((1<<j) for j,c in enumerate(C) if kronecker_symbol(c,u)==-1))
    V,_=local(8)
    good={x for x in V if all(not w or sum(x)%8==0 for w in words)}
    return rank(words),good


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    halves=set(product([0,4],repeat=2))
    if local(8)!=(halves,16) or local(3)!=({(0,0)},1):
        raise RuntimeError("wrong inertia-fixed division points")
    if local(3,naive=True)[1]!=3:
        raise RuntimeError('the dependent odd lifts escaped')
    if local(8,False)[1]<=16:
        raise RuntimeError("the missing branch direction did not register")
    if ordinary((7,12,15,16),24,16)!=(0,halves):
        raise RuntimeError("square pivot lost an unramified half")
    if ordinary((1,2,3,4),24,1)!=(3,{(0,0),(4,4)}):
        raise RuntimeError("wrong negative pivot rank")
    print("Affine inertia permits only halves and two-torsion. "
          "The square pivot preserves both independent halves.")


if __name__=="__main__":
    main()
