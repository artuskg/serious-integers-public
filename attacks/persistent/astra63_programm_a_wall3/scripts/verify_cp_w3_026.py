#!/usr/bin/env python3
"""Reproduce tame transfer and wild growth for actual cyclic quotients."""
from argparse import ArgumentParser
from subprocess import run

PROGRAM = r"""
f=subst(polmodular(2),x,5); K=nfinit(f);
print(K.disc)
{
for(i=1,2,
 p=[5,1723][i]; q=idealprimedec(K,p);
 print([p,vecsort(vector(#q,t,
  [q[t].e,q[t].f,idealval(K,y,q[t]),idealval(K,y-1728,q[t])]))])
)
}
p=7; F=polmodular(p);
{
for(k=0,1,
 a=1+7*k; f=subst(F,x,a);
 g=factorpadic(f,p,7)[,1];
 E=ellinit([3*a/(1728-a),2*a/(1728-a)]);
 print([a,ellap(E,p),polisirreducible(f),
  vecsort(vector(#g,j,poldegree(g[j]))),
  valuation(poldisc(f),p),valuation(nfdisc([f,[p]]),p)])
)
}
"""


def main():
    gp = run(["gp", "-fq", "-s", "64000000"], input=PROGRAM, text=True,
             capture_output=True, check=True)
    if gp.stderr:
        raise ValueError(gp.stderr)
    data = gp.stdout.strip().splitlines()
    if data[:3] != ["-43075", "[5, [[3, 1, 3, 0]]]",
                    "[1723, [[1, 1, 0, 1], [2, 1, 0, 0]]]"]:
        raise ValueError(("lost inertia at one of the two special values", data))
    if data[3:] != ["[1, -3, 1, [1, 7], 9, 7]", "[8, -3, 1, [1, 1, 6], 11, 5]"]:
        raise ValueError(("wrong wild branch or maximal-order comparison", data))
    print("Tame transfer at both exceptional residues, wild degree-seven branch "
          "and a tame lift with larger polynomial discriminant reproduced.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
