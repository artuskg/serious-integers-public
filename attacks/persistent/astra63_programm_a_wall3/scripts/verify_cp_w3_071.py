#!/usr/bin/env python3
"""Inertia in specialized function fields at a simple and a critical coordinate."""
import argparse
import subprocess

GP = r"""
{
  t=19/77;
  X=x^3-x+1-t^2;
  if(!polisirreducible(X),error("cubic fiber did not specialize"));
  for(i=1,2,
    U=polresultant(X,t*y-(x-[0,1][i]),x);
    if(!polisirreducible(U) || poldegree(U)!=3,error("lost moduli coordinate"));
    E=nfinit(polredbest(U));
    for(j=1,2,
      q=[7,11][j]; dec=idealprimedec(E,q);
      if(#dec!=1 || dec[1].e!=3 || valuation(E.disc,q)!=2,
         error("bad cubic different")));
    print("cubic coordinate ",i," absolute discriminant ",E.disc));
  T=polcompositum(x^6-77,x^2-5,2);
  if(!polisirreducible(T) || poldegree(T)!=12,error("base intersection"));
  A=polresultant(x^6-77,y-x-x^2,x); B=polresultant(x^6-77,y-x^2,x);
  if(poldegree(A)!=6 || !polisirreducible(A) || B!=(y^3-77)^2,
     error("critical projection did not drop degree"));
  D=nfdisc(T); D1=nfdisc(A); D2=nfdisc(y^3-77);
  for(j=1,2,q=[7,11][j];
    if([valuation(D,q),valuation(D1,q),valuation(D2,q)]!=[10,5,2],
       error("normalized different under base change")));
  if(polisirreducible(x^6-77^2),error("denominator multiplicity ignored"));
  C=x^6-7^2*11^3;
  if(!polisirreducible(C),error("complementary indices failed to generate"));
  DC=nfdisc(C);
  if(valuation(DC,7)!=4 || valuation(DC,11)!=3,
     error("partial local indices failed to predict the different"));
  print("simple and critical coordinates have distinct tame deficits")
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    proc = subprocess.run(["gp", "-fq"], input=GP, text=True,
                          capture_output=True, check=True)
    if proc.stderr.strip() or "distinct tame deficits" not in proc.stdout:
        raise ValueError(proc.stderr + proc.stdout)
    print(proc.stdout.strip())


if __name__ == "__main__":
    main()
