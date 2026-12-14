#!/usr/bin/env python3
"""Compare cyclic, point-modulo-sign, and two-isogenous target fields."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""
E=ellinit([-1,1]); j0=E.j;
A=subst(polmodular(2,0,x,y),x,j0);
B=polresultant(A,polmodular(2,0,y,z),y)/(z-j0)^3;
C=polresultant(B,polmodular(3,0,z,w),z);
print([poldegree(C),polisirreducible(C)])
f=elldivpol(E,12,x)*elldivpol(E,2,x)/(elldivpol(E,6,x)*elldivpol(E,4,x));
print([poldegree(f),polisirreducible(f)])
R=x^3-x+1; t=Mod(x,R);
a=3*t; b=3*t^2-1;
B2=ellinit([0,-2*a,0,a^2-4*b,0]);
P=polresultant(R,(3*x)^2-4*(3*x^2-1)-y^2,x);
print([poldegree(minpoly(B2.j)),poldegree(P),polisirreducible(P)])
"""


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    result = run(["gp", "-fq", "-s", "128000000"], input=GP, check=True,
                 text=True, capture_output=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    got = [literal_eval(s) for s in result.stdout.splitlines()]
    if got != [[24, 1], [48, 1], [3, 6, 1]]:
        raise RuntimeError(f"wrong degree or factorization: {got}")
    print("Level twelve separates subgroup and signed-point fields; the dual two-torsion has sextic halves.")


if __name__ == "__main__":
    main()
