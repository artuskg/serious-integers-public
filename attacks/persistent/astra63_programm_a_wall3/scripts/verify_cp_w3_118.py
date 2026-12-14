#!/usr/bin/env python3
"""A one-prime certificate for two genus-two residual tests."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""{verify(q,B,Z)=
 my(E=vector(#Z),F=vector(#Z,j,vector(2,i,
  my(P=hyperellcharpoly(Mod(1,q)*(x-Z[j])*prod(k=1,4,x-4*(i-1)-k)));
  [P,charpoly(Mod(x,P)^2)])));
 for(i=1,2,forprime(p=3,B,
   my(a=0,c=0);
   for(j=1,#Z,
     if(polisirreducible(F[j][i][1]*Mod(1,p)),
       if(polisirreducible(F[j][i][2]*Mod(1,p)),a++;c=j))
   );
   if(!a,error("uncovered prime ",p," slot ",i));
   if(a==1 && !E[c],E[c]=[i,p])
 ));
 print(E)
};
verify(257,251,[124,142,22,90,114,13])
"""


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    res = run(["gp","-fq"],text=True,input=GP,capture_output=True,check=True)
    if res.stderr.strip():
        raise RuntimeError(res.stderr)
    if literal_eval(res.stdout.strip())!=[[1,5],[1,3],[1,17],[1,7],[1,103],[2,79]]:
        raise RuntimeError("the indispensable residues have changed")
    print("The simple residue branches over 257 pass both genus-two tests "
          "through 251. Removing any designated branch loses a witness.")


if __name__=="__main__":
    main()
