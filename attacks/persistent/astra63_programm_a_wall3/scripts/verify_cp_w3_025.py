#!/usr/bin/env python3
"""Test a single-pole invariant and the different after lifting its point."""
from argparse import ArgumentParser
from subprocess import run

PROGRAM = r"""
a=Mod(x,x^2-3*x+2^22);
K=nfinit(a.mod);
u=1/(1728*a-1);
E=ellinit([3*u,2*u]);
s=1/49;
F=s^3+3*u*s+2*u;
f=subst(minpoly(F),x,x^2);
if(E.j!=1/a || !polisirreducible(f),error("invariant or point field"))
print([K.disc,vecsort(vector(2,i,idealval(K,E.j,idealprimedec(K,2)[i])))])
DK=nfdisc(f);
{
for(i=1,3,
  ell=[7,4093,4099][i];
  q=idealprimedec(K,ell)[1];
  print([ell,q.e,idealval(K,E.disc,q),idealval(K,F,q),valuation(DK,ell)])
)
}
print(nfdisc(x^2-3*x+2^30))
"""


def main():
    gp = run(["gp", "-fq"], input=PROGRAM, text=True, capture_output=True, check=True)
    if gp.stderr:
        raise ValueError(gp.stderr)
    data = gp.stdout.strip().splitlines()
    if data != ["[-16777207, [-22, 0]]", "[7, 1, 0, -6, 0]",
                "[4093, 2, 0, 0, 2]", "[4099, 2, 0, 0, 2]", "-852007"]:
        raise ValueError(("support, good different, or nonmaximal-order control", data))
    print("One dyadic pole, good ramification through a quartic point field, "
          "and a nonmaximal quadratic order reproduced.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
