#!/usr/bin/env python3
"""Check the original-field support and a height on a squarefree twist."""
from argparse import ArgumentParser
from fractions import Fraction
from math import log
from subprocess import run

PROGRAM = r"""
a=59;b=30;d=a*b*(a-b)*(a+b);E=ellinit([-d^2,0]);P=[d*a/b,(d/b)^2];
print([ellisoncurve(E,P),ellorder(E,P),E.j,ellglobalred(E)[1]]);
p=factor(d)[,1];
print(vector(#p,i,[p[i],elllocalred(E,p[i])[2],valuation(ellmul(E,P,2)[1]/d,p[i])]));
print(ellheight(E,P))
"""


def main():
    gp = run(["gp", "-fq"], input=PROGRAM, text=True, capture_output=True, check=True)
    if gp.stderr:
        raise ValueError(gp.stderr)
    rows = gp.stdout.strip().splitlines()
    if rows[:2] != ["[1, 0, 1728, 333920071310400]",
                    "[[2, -6, -3], [3, -1, -1], [5, -1, -1], [29, -1, -1], "
                    "[59, -1, -1], [89, -1, -1]]"]:
        raise ValueError(("support, types or ramified formal return", rows))
    z = Fraction(59, 30)
    for _ in range(6):
        z = (z*z+1)**2 / (4*z*(z*z-1))
    limit_estimate = log(max(abs(z.numerator), z.denominator)) / 4**6
    if abs(limit_estimate - float(rows[2])) > (5*log(2)/3)/4**6:
        raise ValueError(("normalized duplication versus PARI height", rows))
    print("Additive support and formal returns on a squarefree twist verified. "
          "Untwisted duplication agrees with the independent height convention.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
