#!/usr/bin/env python3
"""A quadratic abscissa orbit collapsing under duplication, repaired by translation."""
import ast
import subprocess
import sys

GP = r"""
R=(8*x-x^2-1)^2-5;
K=nfinit(R); z=Mod(x,R); u=8*z-z^2-1;
E=ellinit([0,1,0,1+u,0],K);
P=[z,3*z]; T=[0,0]; Q=[8-z,3*(8-z)];
if(!ellisoncurve(E,P)||!ellisoncurve(E,Q),error("points off curve"))
V=ellmul(E,P,2); W=elladd(E,V,T);
print([elladd(E,P,T)==ellneg(E,Q),V[1]==ellmul(E,Q,2)[1],V[1]==W[1]])
{
  for(i=1,3,p=[3,5,71][i]; S=idealprimedec(K,p);
    print(vecsort(vector(#S,j,[S[j].e,S[j].f,idealval(K,E.disc,S[j]),
           idealval(K,E.j,S[j]),idealval(K,V[1],S[j]),idealval(K,W[1],S[j])])))
  )
}
"""


def main():
    if sys.argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    result = subprocess.run(["gp", "-fq"], input=GP, text=True,
                            check=True, capture_output=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    data = [ast.literal_eval(s) for s in result.stdout.splitlines()]
    if data != [[1, 1, 0], [[1, 2, 0, 0, -2, 2]]*2, [[4, 1, 0, 0, 2, -2]],
                [[1, 1, 0, 0, 0, 0]]*2 + [[1, 2, 1, -1, 0, 0]]]:
        raise RuntimeError(f"unexpected collisions or reduction profiles: {data}")
    print("The doubles coincide on the Kummer line; adding the two-torsion restores distinct rows.")


if __name__ == "__main__":
    main()
