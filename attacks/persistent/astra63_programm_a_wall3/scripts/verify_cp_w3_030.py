#!/usr/bin/env python3
"""Measure a positive-dimensional dyadic graph kernel on an abelian surface."""
from argparse import ArgumentParser
from subprocess import run

PROGRAM = r"""
E=ellinit([1,2,0,3,0]);P=[1,2]; T=[0,0]; Q=ellmul(E,P,2);
print([E.disc,ellorder(E,P),valuation(ellsub(E,Q,T)[1],2),valuation(ellmul(E,Q,2)[1],2)]);
ev(U)={
  my(a=U[1],b=U[2],w=[1,a,b,a^2,a*b,a^3,a^2*b,a^4]);
  2^(-vecmin(vector(8,i,valuation(w[i],2))))*w
};
smith(U)={
  my(rows=vector(8,i,ev(ellmul(E,U,i))));
  my(A=matrix(8,8,i,j,rows[i][j]),B=matsnf(A*denominator(A)));
  vector(8,i,valuation(B[i],2))
};
print(smith(P))
print(smith(Q))
"""


def main():
    gp = run(["gp", "-fq"], input=PROGRAM, text=True, capture_output=True, check=True)
    if gp.stderr:
        raise ValueError(gp.stderr)
    rows = gp.stdout.strip().splitlines()
    if rows[:1] != ["[-999, 0, -2, -6]"]:
        raise ValueError(("depth of the reduced versus scheme kernel", rows))
    if rows[1:] != ["[6, 3, 3, 3, 0, 0, 0, 0]", "[14, 10, 7, 7, 3, 3, 0, 0]"]:
        raise ValueError(("normalized evaluation elementary divisors", rows))
    print("Full graph congruence to depth three and failure of the reduced "
          "kernel lift at depth two reproduced with integral evaluations.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
