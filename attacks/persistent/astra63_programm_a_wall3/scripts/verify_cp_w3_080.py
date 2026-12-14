#!/usr/bin/env python3
"""A ramified parameter and a genuinely constant direction in a genus-two pencil."""
from ast import literal_eval
import subprocess
import sys

GP = r"""
jfun(l)=256*(l^2-l+1)^3/(l^2*(1-l)^2);
R=x^16-53*x^8-53;
K=nfinit([R,[53,5]]);
u=Mod(x,R); z=1+u^2;
a=jfun(3*(z+1)/(z+3)); c=jfun(3);
print(poldegree(minpoly(a)))
{
  for(i=1,2,p=[53,5][i]; S=idealprimedec(K,p);
    for(j=1,#S,if(p==53||idealval(K,z,S[j])>0,
      print([p,S[j].e,S[j].f,idealval(K,z,S[j]),
             idealval(K,a,S[j]),idealval(K,a-c,S[j])])
    ))
  )
}
W=nfinit(x^2-10); w=Mod(x,x^2-10);
E=ellinit([0,-4,0,3,0],W);
Q=[5,2*w];
if(!ellisoncurve(E,Q),error("missing point"))
T=ellmul(E,Q,2); v=idealprimedec(W,5)[1];
print([v.e,idealval(W,E.disc,v),idealval(W,T[1],v),idealval(W,T[2],v)])
"""


def main():
    if sys.argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    r = subprocess.run(["gp", "-fq"], input=GP, capture_output=True,
                       text=True, check=True)
    if r.stderr.strip():
        raise RuntimeError(r.stderr)
    rows = [literal_eval(s) for s in r.stdout.splitlines()]
    want = [8, [53, 16, 1, 0, 0, 2], [5, 1, 1, 1, -2, -2],
            [5, 1, 1, 1, -2, -2], [2, 0, -2, -3]]
    if rows != want:
        raise RuntimeError(f"unexpected variable or constant directions: {rows}")
    print("The moving invariant detects index eight; the constant point doubles into a torsion-free disk.")


if __name__ == "__main__":
    main()
