#!/usr/bin/env python3
"""Compute a boundary failure by independent kernel and modular equations."""
from argparse import ArgumentParser
from subprocess import run

PROGRAM = r"""
a=-32768;u=a/(1728-a);E=ellinit([3*u,2*u]);
f=factor(elldivpol(E,5,z))[2,1]; t=Mod(z,f);
s=(3*t^2+E.a4)^2/(4*(t^3+E.a4*t+E.a6))-2*t;
g=(x-t)*(x-s); B=ellinit(ellisogeny(E,g,1));
print([ellap(E,5),valuation(E.disc,5),poldegree(f),poldegree(minpoly(B.j))]);
res(h)=lift(factor(Mod(1,5)*h));
print([res(minpoly(t+s)),res(minpoly(t*s)),valuation(norm(B.disc),5)]);
h=subst(minpoly(B.j),x,x+a);
print([vector(5,i,valuation(polcoef(h,i-1),5)),nfdisc(h)]);
print(h == subst(factor(subst(polmodular(5),x,a))[2,1],y,x+a));
"""


def main():
    gp = run(["gp", "-fq", "-s", "64000000"], input=PROGRAM, text=True,
             capture_output=True, check=True)
    if gp.stderr:
        raise ValueError(gp.stderr)
    rows = gp.stdout.strip().splitlines()
    if rows[:2] != ["[-3, 0, 8, 4]", "[Mat([x + 3, 4]), Mat([x + 1, 4]), 0]"]:
        raise ValueError(("common reduction of the etale kernel", rows))
    if rows[2:] != ["[[1, 1, 1, 1, 0], -1375]", "1"]:
        raise ValueError(("Eisenstein quartic or modular comparison", rows))
    print("Velu quotients share an etale kernel on reduction, and the shifted "
          "invariant matches the Eisenstein factor of the modular polynomial.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
