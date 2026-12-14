#!/usr/bin/env python3
"""A degree-21 shared abscissa defeats three rows but not four."""
import argparse
import subprocess

PROGRAM = r"""
d=107433217; rt=Mod(y,y^2-d); b=1727; be=10368+rt; a=(1+b*be^2)/1728;
if(!issquarefree(d)||denominator(lift(a))!=1||norm(a)!=(79*787)^2||gcd(trace(a),norm(a))!=1,error("wrong input"));
A=3*b; B=2*b^2*be; E=ellinit([A,B]);
g=x^3+A*x+B; h=3*x^4+6*A*x^2+12*B*x-A^2;
s=x^6+5*A*x^4+20*B*x^3-5*A^2*x^2-4*A*B*x-8*B^2-A^3;
T=h^3*conj(g)^2*conj(s); R=lift((T-conj(T))/rt); R=R/content(R);
if(poldegree(R)!=21||!polisirreducible(R*Mod(1,13)),error("abscissa degree"));
if(valuation(pollead(R),5)!=1||polcoef(R,20)||valuation(polcoef(R,19),5),error("escaping root"));
if(valuation(norm(E.disc),5),error("wrong reduction"));
dx(m)={
  my(z=ellxn(E,m));
  if(poldegree(gcd(R,lift(z[2]*conj(z[2]))))>0,error("invalid denominator"));
  return(Mod(z[1]-x*z[2],R)/Mod(z[2],R))
};
delta(m)={
  my(U=dx(2),V=dx(m));
  return(U*Mod(conj(lift(V)),R)-V*Mod(conj(lift(U)),R))
};
if(delta(3)!=0||delta(4)==0,error("wrong rank transition"));
print("verified")
"""


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--self-test", action="store_true", required=True)
    p.parse_args()
    result = subprocess.run(["gp", "-fq", "-s", "64000000"], input=PROGRAM,
                            text=True, capture_output=True, check=True, timeout=40)
    if result.stderr or result.stdout.strip() != "verified":
        raise ValueError((result.stdout, result.stderr))
    print("PASS: degree-21 escaping root, vanishing third row and surviving fourth")
