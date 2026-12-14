#!/usr/bin/env python3
"""A connected quotient and a chosen isogenous representative need not count alike."""
from argparse import ArgumentParser
from subprocess import run

PROGRAM = r"""
u=Mod(z,z^2-13); K=nfinit(z^2-13); v=idealprimedec(K,13)[1];
E=ellinit([0,1+u,0,2-u,0],K); P=[1,2]; T=[0,0];
f=ellisogeny(E,T); B=ellinit(f[1],K); R=ellinit([0,-2]);
print([ellorder(E,P),ellorder(E,T),ellorder(R,[3,5])]);
print([ellisogenyapply(f[2],T),ellorder(B,ellisogenyapply(f[2],P))]);
{
for(i=1,2,
 C=[E,B][i]; j=C.j;
 print([idealval(K,C.disc,v),idealval(K,j-subst(lift(j),z,-u),v),
  denominator(polcoef(lift(j),1))])
)
}
"""


def main():
    gp = run(["gp", "-fq", "-s", "64000000"], input=PROGRAM, text=True,
             capture_output=True, check=True)
    if gp.stderr:
        raise ValueError(gp.stderr)
    rows = gp.stdout.strip().splitlines()
    if rows[:2] != ["[0, 2, 0]", "[[0], 0]"]:
        raise ValueError(("connected quotient and isogenous torsion loss", rows))
    if rows[2:] != ["[0, 1, 3]", "[0, 1, 9]"]:
        raise ValueError(("good marked ramification through the two-isogeny", rows))
    print("The chosen isogeny loses a torsion class. Both invariants keep "
          "the ramified quadratic field at the good prime.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
