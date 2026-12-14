#!/usr/bin/env python3
"""Compare primitive coefficient orders and ramified cubic root clusters."""
import argparse
import ast
import subprocess

CODE = r"""
d=5756529553; w=1098; b=1727; K=nfinit(y^2-d); r=Mod(y,y^2-d);
be=1728*w+25*r; a=(1+b*be^2)/1728;
if(K.disc!=d||norm(a)!=2082078109^2||!isprime(2082078109)||gcd(norm(a),trace(a))!=1,error("support"));
if(#idealprimedec(K,5)!=1||!polisirreducible(Mod(1,5)*(y^2-d)),error("wrong local base"));
{
for(j=0,2,
  u=5^j*r;
  J=nfinit(x^6-d*5^(2*j));
  ordmat=Mat([nfalgtobasis(K,1),nfalgtobasis(K,be),nfalgtobasis(K,u)]);
  h=abs(matdet(mathnf(ordmat)));
  C=idealprimedec(J,5);
  F=x^3-u;
  if(!polisirreducible(x^6-d*5^(2*j)),error("wrong abscissa degree"));
  print([h,valuation(J.disc,5),#C,C[1].e,idealval(J,x,C[1]),valuation(norm(polresultant(F,conj(F),x)),5)]);
)
}
"""


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--self-test", required=True, action="store_true")
    args.parse_args()
    p = subprocess.run(["gp", "-fq"], input=CODE, capture_output=True,
                       text=True, check=True, timeout=60)
    if p.stderr:
        raise ValueError(p.stderr)
    data = list(map(ast.literal_eval, p.stdout.splitlines()))
    if data != [[2, 0, 3, 1, 0, 0], [10, 4, 1, 3, 1, 6],
                [50, 4, 1, 3, 2, 12]]:
        raise ValueError(("coefficient orders or root contacts", data))
    print("PASS: primitive orders, cubic ramification and cross-resultant depths")
