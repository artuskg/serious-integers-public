#!/usr/bin/env python3
"""A ramified good quotient inside a surface with a multiplicative factor."""
from argparse import ArgumentParser
from subprocess import run

PROGRAM = r"""
K=nfinit(z^2-13); a=Mod(z,z^2-13); p=idealprimedec(K,13)[1];
E=ellinit([0,a,0,1,13]); F=ellinit([0,1,0,13*a,169]);
print([K.disc,p.e,poldegree(minpoly(E.j)),idealval(K,E.j-subst(lift(E.j),z,-a),p)]);
print(vector(4,i,idealval(K,[E.disc,E.j,F.disc,F.j][i],p)));
u=Mod(8,17); print(hyperellcharpoly(x^6+u*x^4+x^2+13));
print([ellap(ellinit([0,u,0,1,13])),ellap(ellinit([0,1,0,13*u,169]))]);
"""


def main():
    gp = run(["gp", "-fq"], input=PROGRAM, text=True, capture_output=True, check=True)
    if gp.stderr:
        raise ValueError(gp.stderr)
    rows = gp.stdout.strip().splitlines()
    if rows[:2] != ["[13, 2, 2, 3]", "[0, 0, 4, -4]"]:
        raise ValueError(("marked ramification or reduction types", rows))
    if rows[2:] != ["x^4 + 2*x^3 + 31*x^2 + 34*x + 289", "[-3, 1]"]:
        raise ValueError(("genus-two point count versus quotient traces", rows))
    print("The marked quotient is good at its ramified prime while the other "
          "quotient is multiplicative. The surface Frobenius matches both factors.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
