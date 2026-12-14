#!/usr/bin/env python3
"""The degree-eight incidence obstruction at conductor 5077."""
import argparse
import subprocess

GP = r"""
{
  aa=[0,0,1,-7,6]; E=ellinit(aa); S=[[-1,3],[-3,0],[0,2]];
  if(E.disc!=5077 || !isprime(E.disc),error("conductor support"));
  for(i=1,3,if(!ellisoncurve(E,S[i]),error("nonpoint")));
  rows=matrix(3,3);
  for(i=1,3,
    q=[7,23,47][i]; ep=ellinit(aa,q); n=ellcard(ep);
    if(valuation(n,3)!=1,error("no unique projection"));
    v=vector(3,j,ellmul(ep,S[j],n/3));
    b=v[[2,1,3][i]]; if(b==[0],error("no generator"));
    for(j=1,3,rows[i,j]=if(v[j]==[0],0,if(v[j]==b,1,-1))));
  if(matdet(rows)%3==0,error("dependent points modulo three"));
  R=elldivpol(E,3);
  if(!polisirreducible(R) || polgalois(R)[1]!=24,error("residual action"));
  W=4*x^3-28*x+25;
  for(i=1,2,
    T=polresultant(R,y^2-[-3,1][i]*W,x);
    if(poldegree(T)!=8 || !polisirreducible(T),error("wrong field"));
    P=polredbest(T);
    if(nfdisc(P)!=-3^7*5077^4,error("different"));
    B=bnfinit(P,1);
    if(B.cyc!=[[3,3],[3]][i] || bnfcertify(B)!=1,error("unconditional class group"));
    print(["functional","point"][i]," class invariants ",B.cyc));
  print("CERTIFIED")
}
"""


def incidence(p, n):
    from itertools import product
    from sympy import Matrix, eye
    vectors = [v for v in product(range(p), repeat=n) if any(v)]
    dot = lambda x, y: sum(a*b for a, b in zip(x, y)) % p
    a, b = (Matrix([[int(dot(x, y) == t) for x in vectors] for y in vectors])
            for t in (1, 0))
    expected = p**(n-1)*eye(len(vectors))
    if a*(a-b).T != expected or a*a.T == expected:
        raise ValueError("inverse needs the zero incidence correction")
    if any(z % p for z in a*Matrix(vectors)):
        raise ValueError("incidence does not annihilate degree-one functions")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    incidence(3, 2)
    incidence(3, 3)
    proc = subprocess.run(["gp", "-fq", "-s", "250000000"], input=GP,
                          text=True, capture_output=True, check=True)
    if proc.stderr.strip() or proc.stdout.splitlines() != [
            "functional class invariants [3, 3]", "point class invariants [3]", "CERTIFIED"]:
        raise ValueError(proc.stderr + proc.stdout)
    print(proc.stdout.strip())


if __name__ == "__main__":
    main()
