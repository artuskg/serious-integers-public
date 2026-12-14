#!/usr/bin/env python3
"""Paired covolumes on a skew flag and an unequal-span obstruction."""
from math import lcm
from sys import argv

from sympy import Matrix, Rational, diag, eye, kronecker_product
from sympy.matrices.normalforms import hermite_normal_form


def intersection(W,L):
    # Coefficients a with L^{-1}W a integral form the dual of the row lattice.
    X=L.inv()*W
    d=lcm(*[int(a.q) for a in X])
    H=hermite_normal_form((d*X.T).applyfunc(int))
    return d*W*H.T.inv()


def profile(A,order):
    W=A
    sizes=[0]*len(order)
    for i in order:
        M=W[2*i:2*i+2,:]
        sizes[i]=M.rank()
        N=M.nullspace()
        if not N:break
        W=W*Matrix.hstack(*N)
    return sizes


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    U=Matrix([[Rational(1,3),Rational(1,6),Rational(1,9)],
              [0,1,Rational(1,3)],[0,0,3]])
    M=Matrix([[1,7],[0,1]])
    e=eye(6)
    W=Matrix.hstack(e[:,0]+e[:,5],e[:,2]+e[:,4],e[:,1])
    V=kronecker_product(U,M)
    X=kronecker_product(U.inv().T,M)
    P=intersection(W,V)
    Q=intersection(W,X)
    if profile(P,[2,1,0])!=[1,0,2] or profile(Q,[0,1,2])!=[2,1,0]:
        raise RuntimeError("the two kernel flags have changed")
    D=(P.T*P).det()*(Q.T*Q).det()
    if D!=306110016:
        raise RuntimeError("flag gain failed")
    R=kronecker_product(diag(Rational(1,3),1,3),eye(2))
    J=intersection(W,R)
    H=intersection(W,R.inv())
    if (J.T*J).det()*(H.T*H).det()!=11664:
        raise RuntimeError("diagonal flag gain failed")
    A=intersection(e[:,0],V)
    B=intersection(e[:,4],X)
    if (A.T*A).det()*(B.T*B).det()>=1:
        raise RuntimeError("wrong-span obstruction missed")
    print("Opposite volume profiles retain a positive slope factor. "
          "Unrelated rational spans violate the paired floor.")


if __name__=="__main__":
    main()
