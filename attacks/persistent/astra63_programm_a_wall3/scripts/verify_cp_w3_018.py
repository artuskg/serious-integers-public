#!/usr/bin/env python3
"""Compare the conjugate elliptic cubics with the predicted unramified fields."""
import argparse
from subprocess import run

PROGRAM = r"""
b=1727;
test(w)={
  my(P=b,Q=1728*b*w^2+1,g,h,s,m,c1,c2);
  if(gcd(P,Q)>1 || gcd(1+b*w^2,6*b)>1,error("inadmissible norm"));
  g=(x^3+3*b*x+2*b^2*1728*w)^2-4*b^3*P*Q;
  if(!polisirreducible(g),error("paired torsion orbit"));
  s=nfsplitting(g);
  c1=x^3-x-16;c2=x^3+b*x-16*b^2*w;
  m=if(polisirreducible(c2),2,1);
  if(poldegree(s)!=4*3^m,error("unexpected elliptic compositum"));
  for(i=1,2,
    h=[c1,c2][i];
    if(polisirreducible(h),
      if(nfdisc(h)!=[-b,-b*core(Q)][i],error("field discriminant"));
      if(!nfisincl(h,s,1),error("rational cubic missing from splitting field"));
      if(#idealprimedec(nfinit(h),2)!=3,error("dyadic Frobenius"))
    )
  );
  print([w,poldegree(s)])
};
test(6)
test(108)
K=bnfinit(x^2+1727,1);
if(!bnfcertify(K),error("class group not certified"))
print([K.cyc,Vec(bnfisprincipal(K,idealprimedec(K,2)[1],0))%3,Vec(bnfisprincipal(K,idealprimedec(K,3)[1],0))%3])
"""


def main():
    gp = run(["gp", "-fq", "-s", "128M"], input=PROGRAM, text=True,
             capture_output=True, check=True)
    if gp.stderr:
        raise ValueError(gp.stderr)
    data = gp.stdout.strip().splitlines()
    if data[:2] != ["[6, 36]", "[108, 12]"]:
        raise ValueError(("failed to separate the two cases", data))
    if data[2:] not in ([f"[[36], [0], [{j}]]"] for j in (1, 2)):
        raise ValueError(("expected opposite cubic tests at 2 and 3", data))
    print("Elliptic splitting fields distinguish the two cases. "
          "The discriminant -1727 character kills 2 and detects 3.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
