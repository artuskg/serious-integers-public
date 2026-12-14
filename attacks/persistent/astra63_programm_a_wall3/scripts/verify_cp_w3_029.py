#!/usr/bin/env python3
"""Detect a rank drop and a nontrivial special kernel, independently."""
from argparse import ArgumentParser
from subprocess import run

PROGRAM = r"""
E=ellinit([0,0,1,0,0]); F=ellinit([0,0,1,-1,0]); P=[0,0];
v4(Q)=if(#Q==1,[0,0,0,1],[1,Q[1],Q[2],Q[1]^2]);
X=matrix(16,4,i,j,v4(ellmul(E,P,i))[j]);
Y=matrix(16,4,i,j,v4(ellmul(F,P,i))[j]);
Z=matrix(16,16,i,j,X[i,1+(j-1)\4]*Y[i,1+(j-1)%4]);
print([ellorder(E,P),ellorder(F,P),matrank(Z),matrank(matrix(4,4,i,j,Y[3*i,j]))]);
C=ellinit([1,0,0,1,0]); t=Mod(z,z^2+z+16)/4;
B=ellinit(ellisogeny(C,[0,0],1)); G=ellisogeny(C,[t,-t/2]);
J=ellinit(G[1]);Q=ellisogenyapply(G[2],[0,0]);
K=nfinit(z^2+z+16); q=idealprimedec(K,2);
{
for(i=1,#q,
 if(idealval(K,t,q[i])>0,
  print(vector(7,j,idealval(K,[C.disc,B.disc,J.disc,t,-t/2,Q[1],Q[2]][j],q[i])))
 )
)
}
print([ellisoncurve(J,Q),ellmul(J,Q,2)])
"""


def main():
    gp = run(["gp", "-fq"], input=PROGRAM, text=True, capture_output=True, check=True)
    if gp.stderr:
        raise ValueError(gp.stderr)
    rows = gp.stdout.strip().splitlines()
    if rows[:1] != ["[3, 0, 12, 4]"]:
        raise ValueError(("rank before and after passage to a subgroup", rows))
    if rows[1:] != ["[0, 0, 0, 2, 1, -2, -3]", "[1, [0]]"]:
        raise ValueError(("special kernel of the product map", rows))
    print("Rank recovered on the connected subgroup. A nonzero special kernel "
          "makes a point formal in the ambient surface only.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
