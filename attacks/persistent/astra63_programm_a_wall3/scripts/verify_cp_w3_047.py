#!/usr/bin/env python3
"""Test the two ways that the matching difference can vanish modulo 2."""
import argparse
import subprocess

PROGRAM = r"""
E=ellinit([1,-16,0,0,1]);P=[0,1];T=[-1/4,1/8];P2=elladd(E,P,T);
depth(Z)=valuation(Z[1]/Z[2],2);
if(valuation(E.disc,2)||ellorder(E,P)||ellorder(E,T)!=2||depth(T)!=1,error("translate"));
rows=matrix(12,9,i,k,ellmul(E,P,i)[1]^((k-1)%3)*ellmul(E,P2,i)[1]^((k-1)\3));
if(matrank(rows)!=8,error("missing bidegree relation or extra dependence"));
a=Mod(t,t^2-15);U=[8+2*a,-4-a];V=elladd(E,U,T);
v(z)=if(z==0,+oo,valuation(norm(Mod(lift(z),t^2-15)),2)/2);
if(!ellisoncurve(E,U)||ellmul(E,U,2)!=[0]||U==V||v(U[2])||v(V[2]),error("kernels"));
A=ellisogeny(E,U); B=ellisogeny(E,V);EA=ellinit(A[1]); EB=ellinit(B[1]);
if(v(EA.disc)||v(EB.disc)||EA.j==EB.j,error("quotient models"));
if(vecmin(apply(v,A[1]-B[1]))!=1,error("incorrect model depth"));
{
for(k=1,3,
  F=A[2][k]-B[2][k];
  for(i=0,poldegree(F,x),
    G=polcoef(F,i,x);
    for(j=0,poldegree(G,y),
      if(v(polcoef(G,j,y))<1,error("different special maps"))
    )
  )
);
}
R=ellisogenyapply(B[2],U);
if(R!=ellisogenyapply(B[2],T)||ellmul(EB,R,2)!=[0]||v(R[1]/R[2])!=1,error("depth"));
if(ellisogenyapply(A[2],U)!=[0]||ellisogenyapply(B[2],V)!=[0],error("quotient"));
print("verified")
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    p = subprocess.run(["gp", "-fq"], input=PROGRAM, capture_output=True,
                       text=True, check=True, timeout=40)
    if p.stderr or p.stdout.strip() != "verified":
        raise ValueError((p.stdout, p.stderr))
    print("PASS: graph translation and distinct dyadic quotients reach depth one")
