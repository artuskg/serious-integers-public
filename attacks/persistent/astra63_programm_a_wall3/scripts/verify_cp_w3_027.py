#!/usr/bin/env python3
"""Check actual points on both kinds of isomorphic marked conjugates."""
from argparse import ArgumentParser
from subprocess import run

PROGRAM = r"""
c=polcompositum(x^3-5,864^2*x^4+1723,1)[1];
u=c[2];t=c[3];w=-864*t^2; E=ellinit([-u/48,-w/864]); P=[0,t];
print([poldegree(c[1]),lift(E.disc),lift(E.j),ellisoncurve(E,P)]);
print(vector(2,i,valuation(norm(ellmul(E,P,i+1)[1]),5)));
D=-1727; r=D-1/48-1/864;
g=x^4-D*r^2; t=Mod(x,g); z=t^2/r;
E=ellinit([-1/48,-z/864]); P=[z,t];
print([polisirreducible(g),lift(E.disc),lift(E.j),ellisoncurve(E,P)]);
{
for(i=1,2,
 p=[11,157][i];
 print([p,valuation(norm(P[1]),p),valuation(norm(ellmul(E,P,2)[1]),p)])
)
}
"""


def main():
    gp = run(["gp", "-fq", "-s", "64000000"], input=PROGRAM, text=True,
             capture_output=True, check=True)
    if gp.stderr:
        raise ValueError(gp.stderr)
    data = gp.stdout.strip().splitlines()
    if data[:2] != ["[12, 1, 5, 1]", "[8, -16]"]:
        raise ValueError(("order-three residual automorphism", data))
    if data[2:] != ["[1, 1, 1, 1]", "[11, 2, -2]", "[157, 2, -2]"]:
        raise ValueError(("order-four residual automorphism", data))
    print("Verified the first formal returns at the two exceptional invariant "
          "values on points of degrees twelve and four.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
