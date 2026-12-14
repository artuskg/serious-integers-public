#!/usr/bin/env python3
"""Compute simultaneous inertia directly on lifted modular branches."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""
P=polmodular(2,0,x,y);
R=polrootsmod(subst(P,x,1),61);
{
  moving=vector(30,k,1);
  forprime(d=2,5,
    A=polresultant((x-1)^d-61,P,x);
    if(!polisirreducible(A),error("smaller target"));
    K=nfinit([A,[61]]); S=idealprimedec(K,61);
    print(vector(#S,i,[S[i].e,S[i].f,idealval(K,K.diff,S[i]),
                                   idealval(K,Mod(y*(y-1728),A),S[i])]));
    J=1+Mod(1,61)*t^(30/d)+O(t^30);
    for(i=1,#R,
      w=R[i]+O(t^30);
      for(j=1,5,
        val=substvec(P,[x,y],[J,w]);
        if(val==0,break);
        w-=val/substvec(deriv(P,y),[x,y],[J,w])
      );
      if(substvec(P,[x,y],[J,w])!=0||serprec(w,t)<30,error("incomplete Hensel lift"));
      for(k=1,30,
        if(subst(Pol(w,t),t,Mod(4,61)^k*t)==Pol(w,t),moving[k]=0)
      )
    )
  );
  print(select(k->moving[k],vector(30,k,k)))
}
"""


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    result = run(["gp", "-fq", "-s", "128000000"], input=GP,
                 capture_output=True, text=True, check=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    rows = [literal_eval(s) for s in result.stdout.splitlines()]
    want = [[[d, 1, d-1, 0]]*3 for d in (2, 3, 5)]
    want.append([1, 7, 11, 13, 17, 19, 23, 29])
    if rows != want:
        raise RuntimeError(f"field or horizontal inertia pattern changed: {rows!r}")
    print("All lifted degree-two neighbours move simultaneously exactly for primitive tame actions.")


if __name__ == "__main__":
    main()
