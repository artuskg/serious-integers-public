#!/usr/bin/env python3
"""Separate isogeny, invariant and kernel fields in residue characteristic five."""
from argparse import ArgumentParser
from subprocess import run

PROGRAM = r"""
K=nfinit(z^2-5); p=idealprimedec(K,5)[1]; a=Mod(z,z^2-5); t=1+a;
j=(t^2+10*t+5)^3/t; u=(t^2+250*t+3125)^3/t^5;
F=polmodular(5); h=subst(F,x,j);
print([subst(h,y,u)==0,subst(deriv(h,y),y,u)!=0]);
print(vector(2,i,idealval(K,[j,u][i]-subst(lift([j,u][i]),z,-a),p)));
print(vector(2,i,idealval(K,[j,u][i]-1,p)>0));
E=ellinit([-1,0]); f=factor(elldivpol(E,5,z))[2,1]; v=Mod(z,f);
w=(3*v^2-1)^2/(4*(v^3-v))-2*v;
B=ellinit(ellisogeny(E,(x-v)*(x-w),1));
print([ellap(E,5),minpoly(v+w),lift(6*v*w-(v+w)^2)]);
g=minpoly(B.j); print([g,nfdisc(g),valuation(norm(B.j-1728),5)]);
print(subst(subst(F,x,1728),y,x)==(x-1728)^2*g^2)
"""


def main():
    gp = run(["gp", "-fq", "-s", "64000000"], input=PROGRAM, text=True,
             capture_output=True, check=True)
    if gp.stderr:
        raise ValueError(gp.stderr)
    data = gp.stdout.strip().splitlines()
    if data[:3] != ["[1, 1]", "[3, 1]", "[1, 1]"]:
        raise ValueError(("simple degree-five branch with unequal depths", data))
    if data[3:] != ["[-2, x^4 - 20*x^2 - 80, 2]",
                    "[x^2 - 44031499226496*x - 292143758886942437376, 5, 4]", "1"]:
        raise ValueError(("kernel field versus repeated invariant", data))
    print("A simple degree-five branch and a CM branch with quadratic invariant "
          "but quartic kernel field were distinguished.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
