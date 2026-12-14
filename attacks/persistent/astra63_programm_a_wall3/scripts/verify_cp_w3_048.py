#!/usr/bin/env python3
"""Compare an unramified point-class field with its singular integral orbit."""
import argparse
import subprocess

CODE = r"""
E=ellinit([-1,1]);K=nfinit(x^2-29);
if(valuation(E.disc,5)||valuation(E.disc,7)||valuation(E.j*(E.j-1728),5),error("model"));
if(K.disc!=29||#idealprimedec(K,5)!=2,error("field ramification"));
{
for(j=0,1,
  m=4+42*j; a=Mod(x,x^2-29)*5^m;
  r=a^3-a+1;
  if(valuation(norm(r),7)!=1,error("missing simple ramified ordinate"));
  b=sqrt(29+O(5^(m+8)))*5^m;
  c=sqrt(1+b^3-b); d=sqrt(1-b^3+b);
  if(valuation(c-d,5)==0,d=-d);
  if(valuation(c-d,5)!=m,error("wrong section depth"));
  t=12*E.c4/E.c6*a;
  if(valuation(poldisc(minpoly(t)),5)!=2*m,error("point invariant order"));
  u=Mod((3*a^2-1)^2/(4*r)-2*a,x^2-29);
  if(vecmin(apply(q->idealval(K,u,q),idealprimedec(K,7)))!=-1,error("double not formal"))
);
}
print("verified")
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    out = subprocess.run(["gp", "-fq"], input=CODE, text=True, capture_output=True,
                         check=True, timeout=30)
    if out.stderr or out.stdout.strip() != "verified":
        raise ValueError((out.stdout, out.stderr))
    print("PASS: unramified class field, nonmaximal orbit and marked section depth")
