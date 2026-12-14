#!/usr/bin/env python3
"""Dual and ordinary 3-torsion fields at conductor 389, tested without GRH."""
import argparse
import subprocess

GP = r"""
{
  aa=[0,1,1,-2,0]; E=ellinit(aa); S=[[0,0],[1,0]];
  if(E.disc!=389 || !isprime(E.disc) || !ellisoncurve(E,S[1]) ||
     !ellisoncurve(E,S[2]), error("bad elliptic data"));
  for(i=1,2,
    q=[17,19][i]; ep=ellinit(aa,q); n=ellcard(ep);
    if(valuation(n,3)!=1, error("wrong cyclic quotient"));
    a=ellmul(ep,S[1],n/3); b=ellmul(ep,S[2],n/3);
    if(b==[0] || (i==1 && a!=ellneg(ep,b)) || (i==2 && a!=[0]),
       error("dependent images modulo three")));
  R=elldivpol(E,3);
  if(!polisirreducible(R) || polgalois(R)[1]!=24, error("projective image"));
  W=4*x^3+4*x^2-8*x+1;
  for(i=1,2,
    T=polresultant(R,y^2-[-3,1][i]*W,x);
    if(poldegree(T)!=8 || !polisirreducible(T),error("wrong stabilizer field"));
    P=polredbest(T);
    if(nfdisc(P)!=-3^7*389^4,error("different"));
    B=bnfinit(P,1);
    if(B.cyc!=[[3],[]][i] || bnfcertify(B)!=1,error("unconditional class group"));
    if(i==1,
      dec=idealprimedec(B,3);
      for(j=1,#dec,if(bnfisprincipal(B,dec[j],0)!=[0]~,error("nonsplit at three"))));
    print(["functional","point"][i]," class invariants ",B.cyc));
  print("CERTIFIED")
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    proc = subprocess.run(["gp", "-fq", "-s", "120000000"], input=GP,
                          text=True, capture_output=True, check=True)
    if proc.stderr.strip() or proc.stdout.splitlines() != [
            "functional class invariants [3]", "point class invariants []", "CERTIFIED"]:
        raise ValueError(proc.stderr + proc.stdout)
    print(proc.stdout.strip())


if __name__ == "__main__":
    main()
