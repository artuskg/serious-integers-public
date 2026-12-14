#!/usr/bin/env python3
"""Contraction ranks on support kernels and two sharp degree exponents."""
from fractions import Fraction as Q
from itertools import combinations, product
from sys import argv

from sympy import Matrix, Rational, diag, eye, zeros


def contraction(A):
    return max(Matrix.hstack(*(B*Matrix(x) for B in A)).rank()
               for x in product((0,1),repeat=A[0].cols))


def densities(A,b):
    n=len(A[0])
    I=range(len(A))
    ans={}
    for r in range(1,len(A)+1):
        for J in combinations(I,r):
            rows=[Matrix.hstack(*(M.reshape(len(M),1) for M in A[i])) for i in I if i not in J]
            V=Matrix.hstack(*Matrix.vstack(*rows).nullspace()) if rows else eye(n)
            if V.cols==0:
                ans[J]=(Q(0),Q(0))
                continue
            rank=0
            for vec in product(*(product((0,1),repeat=A[i][0].cols) for i in J)):
                U=Matrix.vstack(*(Matrix.hstack(*(M*Matrix(x) for M in A[i]))
                                   for i,x in zip(J,vec)))
                rank=max(rank,(U*V).rank())
            weight=sum(b[i] for i in J)
            ans[J]=(Q(V.cols,weight),Q(rank,weight))
    return ans


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    R=[eye(4).row(i) for i in range(4)]
    S=[v.reshape(2,2) for v in R]
    D=densities([R,S],[2,2])
    if D!={(0,):(0,0),(1,):(0,0),(0,1):(1,Q(3,4))} or contraction(S)!=2:
        raise RuntimeError(("support or contraction",D))
    # A fixed column divided across different copies reuses the same field.
    den=6
    A=diag(Rational(1,den),1)
    P=Matrix([[2,1],[1,1]])
    F=Matrix([[3,1],[1,2]])
    E=[eye(4).row(j).reshape(2,2)*A for j in [0,2]]
    G=Matrix(2,2,lambda i,j:(E[i].T*P*E[j]*F).trace())
    if G.det()!=Rational(1,144) or contraction(E)!=2:
        raise RuntimeError("repeated-column regulator loss")
    # The same matrix rank in one point, but two independent divided columns.
    Y=eye(2)/den
    a=(Y.T*P*Y*F).trace()
    if a!=Rational(5,18) or (Y.T*P*Y).det().q!=den**4:
        raise RuntimeError("two-column denominator")
    print("Collective contraction improves both separate ranks. Shared "
          "and independent divisions incur distinct regulator and point costs.")


if __name__=="__main__":
    main()
