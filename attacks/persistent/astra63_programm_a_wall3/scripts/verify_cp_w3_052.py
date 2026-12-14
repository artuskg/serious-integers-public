#!/usr/bin/env python3
"""Check the limiting tripling pole directly on algebraic families."""
import argparse
import subprocess

PROGRAM = r"""
b=1727;
growth(m,d,x0)={
  my(E=ellinit([3*b,2*b^2*t^(3*d)]),Q=ellxn(E,m,x),N,D);
  N=subst(Q[1],x,x0);D=subst(Q[2],x,x0);
  if(N==0||D==0,error("collapsed multiplication"));
  return(poldegree(N,t)-poldegree(D,t)-d)
};
print([growth(2,3,1),growth(3,3,1),growth(3,2,t),growth(3,2,0)]);
E=ellinit([3*b,2*b^2*t^6]);
f=elldivpol(E,3,x);
X=3/(8*t^6);
print([growth(3,2,X),poldegree(numerator(subst(f,x,X)),t)-poldegree(denominator(subst(f,x,X)),t)]);
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    p = subprocess.run(["gp", "-fq"], input=PROGRAM, text=True,
                       capture_output=True, check=True, timeout=35)
    if p.stderr or p.stdout.splitlines() != ["[-3, 6, 2, 16]", "[40, -12]"]:
        raise ValueError((p.stdout, p.stderr))
    print("PASS: doubling misses the limiting pole, tripling detects it and its cancellation")
