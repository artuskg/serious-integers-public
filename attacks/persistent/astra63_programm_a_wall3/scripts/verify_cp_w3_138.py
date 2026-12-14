#!/usr/bin/env python3
"""A glued symplectic graph and a sharp deficient-rank tensor example."""
from itertools import combinations, product
from sys import argv

from sympy import Matrix, Rational, diag, eye, zeros


def graph(sign):
    J=Matrix([[0,0,1,0],[0,0,0,1],[-1,0,0,0],[0,-1,0,0]])
    U=diag(1,1,sign,sign)
    M=Matrix.vstack(eye(4),U)
    B=Matrix.hstack(M,Matrix.vstack(zeros(4,4),3*eye(4)))
    R=B/3
    form=R.T*diag(3*J,3*J)*R
    return all(x.is_Integer for x in form),B


def layers(B,order):
    points={tuple(int(z)%3 for z in B[:,:4]*Matrix(v)) for v in product(range(3),repeat=4)}
    cost={}
    for i in order:
        cost[i]=int(len({p[i] for p in points})==1)
        points={p for p in points if not p[i]}
    return [cost[j]+cost[j+2] for j in (0,1,4,5)]


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    ok,B=graph(-1)
    if not ok or graph(1)[0] or abs(B.det())!=81:
        raise RuntimeError("wrong integral gluing")
    # Coordinates e1,e2,f1,f2 in each of two distinguishable slots.
    if layers(B,[0,1,4,5,7,6,3,2])!=[1,1,1,1]:
        raise RuntimeError("incorrect paired flags")
    if layers(B,[0,1,4,5,3,2,7,6])!=[0,0,2,2]:
        raise RuntimeError("mispaired flags went undetected")
    D=diag(Rational(1,3),1,1)
    A=[]
    for i,j in combinations(range(3),2):
        T=zeros(3)
        T[i,j]=1
        T[j,i]=-1
        A.append(T*D)
    G=Matrix(3,3,lambda i,j:(A[i].T*A[j]).trace())
    if G.det()!=Rational(200,81):
        raise RuntimeError("trace determinant failed")
    t=max(Matrix.hstack(*(M*Matrix(v) for M in A)).rank() for v in product((0,1),repeat=3))
    if t!=2 or G.det().q!=3**(2*t):
        raise RuntimeError("missing sharp contraction loss")
    M=diag(Rational(1,3),1,1)
    if (M.T*M).det().q!=9:
        raise RuntimeError("full-column determinant lost a prime")
    print("The glued lattice requires opposite flags. A skew matrix space "
          "attains the contraction bound with strict rank deficiency.")


if __name__=="__main__":
    main()
