#!/usr/bin/env python3
"""Nonprincipal pole and nonreal small-prime factor in the B5 norm descent."""
import argparse
import subprocess

CODE = r"""
default(realprecision,600);
b=1727; u=Mod(y,y^2+b); K=bnfinit(y^2+b);
exam(z,q,p)={
  my(T=polcoef(lift(z),1),Z=polcoef(lift(z),0),m=(1-Z)/b,
     tr=(2*Z+b*T^2)/1728,B,P,J,v,j,eta,gen);
  if(!isprime(q)||norm(z)!=(1728*q^p)^2||denominator(m)!=1||denominator(tr)!=1,error("norm input"));
  if(T^2-4*m<=0||issquare(T^2-4*m)||gcd(tr,q)!=1,error("wrong quadratic support"));
  P=idealprimedec(K,q);
  v=apply(s->idealval(K,z,s),P);
  if(vecsort(v)!=[0,2*p],error("pole is not one-sided"));
  B=if(v[1],P[1],P[2]);
  J=idealdiv(K,z,idealpow(K,B,2*p));
  if(idealnorm(K,J)!=1728^2,error("wrong exceptional support"));
  j=bnfisprincipal(K,B);
  gen=nfbasistoalg(K,bnfisprincipal(K,idealpow(K,B,K.no))[2]);
  eta=z^K.no/gen^(2*p);
  if(denominator(nfalgtobasis(K,eta))!=1||norm(eta)!=1728^(2*K.no),error("wrong residual generator"));
  return([j[1][1],eta!=conj(eta),idealval(K,J,idealprimedec(K,3)[1])])
};
if(!bnfcertify(K)||K.cyc!=[36],error("class group"));
r=exam(-1728*(-870409+5100*u)^5,895841,5);
s=exam((1+u)^2*(1+1728*u)^10,5156794369,5);
if(r!=[18,0,3]||s[1]!=0||!s[2]||s[3]==3,error("class or small-prime imbalance lost"));
print("verified")
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    p = subprocess.run(["gp", "-fq", "-s", "64000000"], input=CODE,
                       capture_output=True, text=True, check=True, timeout=40)
    if p.stderr or p.stdout.strip() != "verified":
        raise ValueError((p.stdout, p.stderr))
    print("PASS: nonprincipal pole class and asymmetric small-prime contribution")
