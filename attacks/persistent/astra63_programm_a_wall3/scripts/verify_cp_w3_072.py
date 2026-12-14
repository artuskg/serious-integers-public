#!/usr/bin/env python3
"""Check the tame boundary and wild cases of CP-W3-072 with PARI/GP."""
import ast
import subprocess
import sys

GP = r"""
localdata(R,q)={
    if(!polisirreducible(R),error("unexpected global factors"));
    my(K=nfinit([R,[q]]),S=idealprimedec(K,q),j=Mod(y,R));
    vecsort(vector(#S,i,[S[i].e,S[i].f,idealval(K,K.diff,S[i]),
                         idealval(K,j,S[i]),idealval(K,j-1728,S[i])]));
}
print(localdata(subst(polmodular(7,0,x,y),x,8),7))
print(localdata(polresultant((x-1)^2-5,polmodular(5,0,x,y),x),5))
a=(x^2+10*x+5)^3/x;
b=(x^2+250*x+3125)^3/x^5;
if(substvec(polmodular(5,0,y,z),[y,z],[a,b]),error("wrong degree-five correspondence"))
{
  for(i=1,2,
     n=[5,10][i]; R=(x-1)^n-5;
     for(j=1,2, J=[a,b][j];
       A=polresultant(R,numerator(J)-y*denominator(J),x);
       if(!polisirreducible(A),error("degree drop"));
       print([poldegree(A),valuation(nfdisc([A,[5]]),5),valuation(pollead(A),5),
              valuation(subst(A,y,0),5),valuation(subst(A,y,1728),5)])
     )
  )
}
"""


def main():
    if sys.argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    run = subprocess.run(["gp", "-fq", "-s", "128000000"], input=GP,
                         text=True, capture_output=True, check=True)
    if run.stderr.strip():
        raise RuntimeError(run.stderr)
    got = [ast.literal_eval(s) for s in run.stdout.splitlines()]
    want = [
        [[1, 1, 0, 0, 0], [1, 1, 0, 0, 0], [6, 1, 5, 0, 0]],
        [[2, 1, 1, 0, 0], [10, 1, 15, 0, 0]],
        [5, 9, 0, 0, 0], [5, 9, 0, 0, 0],
        [10, 19, 0, 0, 0], [10, 19, 0, 0, 0],
    ]
    if got != want:
        raise RuntimeError(f"local field or normalized polynomial mismatch: {got!r}")
    print("PARI recovered the index-six loss at seven and the wild marked differents at five.")


if __name__ == "__main__":
    main()
