#!/usr/bin/env python3
"""A rational Hesse pencil with two independent split Tate obstructions."""
import argparse
import subprocess

GP = r"""
{
  aa=[0,1,1,-2,0]; E=ellinit(aa); R=elldivpol(E,3);
  w=1+t; h=1-42*t^2-107*t^3-147*t^4;
  a=4*w*h; b=w*(481*t^3+237*t^2+84*t+4);
  c=w*(-134*t^2-34*t-8); d=w*(13*t+1);
  den=w+3*t*x; u=a*x/den;
  div3=3*u^4+4*b*u^3+6*a*c*u^2+12*a^2*d*u+4*b*a^2*d-(a*c)^2;
  if(den^4*div3!=256*w^8*h^3*R,error("residual lines are different"));
  rhs=4*x^3+4*x^2-8*x+1;
  diff=den^3*((a*w^2/den)^2*rhs-(u^3+b*u^2+a*c*u+a^2*d));
  if((diff%R)!=0,error("wrong lifts of the common lines"));
  family=[0,b,0,a*c,a^2*d];
  if(16*a^2*poldisc(a*x^3+b*x^2+c*x+d,x)!=2^12*389*w^12*h^3,
     error("cubic discriminant"));
  rows=matrix(2,2); S=[[0,0],[1,0]];
  for(i=1,2,
    q=[17,19][i]; value=[6,10][i];
    eq=ellinit(aa,q); n=ellcard(eq);
    if(valuation(n,3)!=1,error("noncyclic local detection"));
    Et=ellinit(subst(family,t,value));
    if(ellap(Et,q)!=1 || valuation(Et.c4,q)>0,error("wrong tangents"));
    pts=vector(2,j,ellmul(eq,S[j],n/3));
    for(j=1,2,rows[i,j]=if(pts[j]==[0],0,if(pts[j]==pts[i],1,-1))));
  if(matdet(rows)%3==0,error("local tests dependent"));
  G=ellminimalmodel(ellinit(subst(family,t,15/11)));
  if(G[1..5]!=[1,0,1,-2403435,42178124345] ||
      abs(G.disc)!=17^3*19^3*389*38833^3,error("specialization"));
  if(ellap(G,3)!=-2 || ellap(G,17)!=1 || ellap(G,19)!=1,error("reduction"));
  print("projection rows ",rows,"; split I3 at 17 and 19")
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    proc = subprocess.run(["gp", "-fq", "-s", "96000000"], input=GP,
                          text=True, capture_output=True, check=True)
    if proc.stderr.strip() or "split I3 at 17 and 19" not in proc.stdout:
        raise ValueError(proc.stderr + proc.stdout)
    print(proc.stdout.strip())


if __name__ == "__main__":
    main()
