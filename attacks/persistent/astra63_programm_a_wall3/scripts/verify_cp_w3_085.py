#!/usr/bin/env python3
"""Incompatible signs at five and seven and actual tensor evaluation ranks."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""
E=ellinit([-1,1]); F=ellinit([34,1]);
P=[[0,1],[1,1]]; Q=[[0,1],[1,6]];
print([valuation(E.j,23),valuation(F.j,23)])
print([elladd(E,P[1],P[2])[1],elladd(F,Q[1],Q[2])[1],ellsub(F,Q[1],Q[2])[1]])
row(V)=vector(4,i,numerator(V[1])^(i-1)*denominator(V[1])^(4-i));
{
  A=matrix(30,16);
  for(i=1,2,for(j=2,16,
    a=row(ellmul(E,P[i],j)); b=row(ellmul(F,Q[i],j));
    A[(i-1)*15+j-1,]=vector(16,t,a[1+(t-1)%4]*b[1+(t-1)\4])
  ));
  print([matrank(Mod(A,101)),matrank(Mod(A,7)),matrank(Mod(A,5))])
}
"""


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    run_gp = run(["gp", "-fq"], input=GP, capture_output=True, check=True,
                 text=True)
    if run_gp.stderr.strip():
        raise RuntimeError(run_gp.stderr)
    data = [literal_eval(s) for s in run_gp.stdout.splitlines()]
    if data != [[-1, 0], [-1, 24, 48], [16, 7, 5]]:
        raise RuntimeError(f"wrong local signs or evaluation ranks: {data!r}")
    print("Opposite signs at seven obstruct a mixed sum; within-group sums still span the tensor space.")


if __name__ == "__main__":
    main()
