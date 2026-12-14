#!/usr/bin/env python3
"""A fixed collection of simple reductions for two growing-degree fibres."""
from subprocess import run
from sys import argv

GP = r"""{test(m,places)=
 my(P=x^2+x^(m-16)*prod(j=1,4,(x^2-4*j^2)^2),R=23*P-1);
 my(pr=primes([3,97]),good=vector(#pr),traces=[]);
 for(j=1,#places,
  my(q=places[j][1],w=Mod(places[j][2],q),z=1/w);
  if(!isprime(q) || subst(R,x,w) || !subst(deriv(R),x,w),error("bad lift"));
  my(f=(x-z)*prod(k=1,4,x-1/(2*k)));
  if(!poldisc(f),error("bad branch"));
  my(F=hyperellcharpoly(f));
  traces=concat(traces,-polcoef(F,3));
  for(i=1,#pr,
   my(p=pr[i],G=Mod(1,p)*F);
   if(p!=q && polisirreducible(G) && poldegree(minpoly(Mod(x^2,G)))==4,good[i]=1)
  )
 );
 if(!vecmin(good),error("missing power witness"));
 print(traces)
};
test(17,[[41,14],[53,36],[53,41],[61,12],[101,38]])
test(19,[[31,28],[41,7],[43,21],[61,3],[79,45],[89,54],[101,58],[107,84],[173,98]])"""


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    proc = run(["gp","-fq"],input=GP,text=True,capture_output=True,check=True)
    if proc.stderr.strip():
        raise RuntimeError(proc.stderr)
    if proc.stdout.splitlines()!=["[4, -4, -8, 12, 4]",
                                 "[-4, -4, 4, 8, -12, -4, -8, 4, -20]"]:
        raise RuntimeError("Frobenius traces changed: "+proc.stdout)
    print("Both fibres have simple local lifts giving irreducible "
          "Frobenius and square at every odd prime through 97.")


if __name__ == "__main__":
    main()
