#!/usr/bin/env python3
"""Compare wild and tame local division fields using independent generators."""
import argparse
import subprocess
from fractions import Fraction as F

GP = r"""
pointdisc(e,m)={
  my(N=25*e,r=2*m,f,g,j,h);
  f=polrecip(5^r*a^e-b^e);
  if(N%r==1, j=(N-1)/r; h=5-x*t^j, j=(N+1)/r; h=5*x-t^j);
  g=polresultant(f,h,t);
  g=g/pollead(g);
  if(poldegree(g)!=N || valuation(polcoef(g,0),5)!=1 ||
       vecmin(vector(N,i,valuation(polcoef(g,i-1),5)))<1,
     error("transformed generator is not Eisenstein"));
  return(vecmin(vector(N,i,if(polcoef(g,i)==0,+oo,N*valuation(i*polcoef(g,i),5)+i-1))))
};
E=ellinit([0,1]); [a,b]=ellxn(E,5,t);
forstep(e=3,5,2,for(m=1,2,print(e," ",m," ",pointdisc(e,m)," ",valuation(nfdisc([(x^25-1)^e-5^m,[5]]),5))))
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    out = subprocess.run(["gp", "-fq", "-s", "128000000"], input=GP,
                         text=True, capture_output=True, check=True, timeout=100)
    if out.stderr:
        raise ValueError(out.stderr)
    fields = {(e, b): (x, y) for e, b, x, y in
              (map(int, line.split()) for line in out.stdout.splitlines())}
    if set(fields) != {(3, 1), (3, 2), (5, 1), (5, 2)}:
        raise ValueError("missing local field")
    for (e, b), pair in fields.items():
        base = F(e-1, e) + (e == 5)
        for level, observed in enumerate(pair, 1):
            value = F(observed, 25*e)
            predicted = base + level - F(24*(b-1), 25*e)
            if value != predicted:
                raise ValueError((e, b, level, value, predicted))
    # In the cubic base the same reduction with b=1 exceeds the b=2 ceiling.
    if F(fields[3, 1][0], 75) <= 1 + F(1, 3) + F(1, 4):
        raise ValueError("contact-order separation was lost")
    print("PASS: independent elliptic uniformizers and unit fields"
          " detect the contact term and wild ground different")


if __name__ == "__main__":
    main()
