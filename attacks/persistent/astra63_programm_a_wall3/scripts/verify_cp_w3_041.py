#!/usr/bin/env python3
"""Exact reciprocal division polynomial comparison at a changing ground field."""
import argparse
import itertools
import math
import subprocess

GP = r"""
checkwindow(primes)={
  my(M=#primes,H=ellinit([-1,0]),K0,U,F,G,s,N,beta,d,xv,v,r,un);
  for(j=1,M,
    my(p=primes[j]);
    F=polrecip(elldivpol(H,p));
    if(poldegree(F)!=(p^2-1)/2 || valuation(pollead(F),p)!=0 ||
        valuation(polcoef(F,0),p)!=1,error("nonintegral reciprocal chart"));
    d=-valuation(content(lift(1/Mod(deriv(F),F))),p);
    if(d<0 || valuation(polresultant(F,1-x^2),p)!=0,
       error("ordinate or derivative test"));
    for(mask=0,2^M-1,
      xv=13*prod(i=1,M,primes[i]^(4-bittest(mask,i-1)));
      r=valuation(quaddisc(xv),p);
      G=polrecip(elldivpol(ellinit([-1,xv]),p));
      v=valuation(content(G-F),p);
      if(v<=2*d || v-d<=1 || poldegree(G)!=poldegree(F),
          error("Krasner control insufficient"));
      print(mask," ",p," ",r)
    );
    G=polrecip(elldivpol(ellinit([-1,13*p]),p));
    if(valuation(content(G-F),p)>2*d,error("shallow control passed"))
  )
};
checkwindow([5,7,11]);
"""


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--self-test", required=True, action="store_true")
    arg.parse_args()
    out = subprocess.run(["gp", "-fq", "-s", "64000000"], input=GP, text=True,
                         capture_output=True, check=True, timeout=80)
    if out.stderr:
        raise ValueError(out.stderr)
    primes = (5, 7, 11)
    by_field = {}
    for line in out.stdout.splitlines():
        mask, p, r = map(int, line.split())
        by_field.setdefault(mask, {})[p] = r
    if any(set(values) != set(primes) for values in by_field.values()):
        raise ValueError("incomplete local data")
    observed = {math.prod(p**e for p, e in values.items())
                for values in by_field.values()}
    expected = {math.prod(row) for row in
                itertools.product(*[(1, p) for p in primes])}
    if observed != expected:
        raise ValueError("the distinct discriminant supports were lost")
    print("PASS: changing ground ramification supports with"
          " matched torsion root disks and ordinate square classes")


if __name__ == "__main__":
    main()
