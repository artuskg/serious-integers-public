#!/usr/bin/env python3
"""Split varying Jacobian with coalescing elliptic invariants at a tame prime."""
import ast
import subprocess
import sys

GP = r"""
jfun(l)=256*(l^2-l+1)^3/(l^2*(1-l)^2);
p=53;
P=(x^2-1)*(x^2-2)*(x^2-4);
U=ellinit([0,-4,0,3,0],p);
V=ellinit([0,-5/2,0,3/2,0],p);
a1=ellap(U); a2=ellap(V);
if(hyperellcharpoly(Mod(1,p)*P)!=(x^2-a1*x+p)*(x^2-a2*x+p),error("elliptic splitting"))
print([lift(U.j),lift(V.j),a1,a2])
{
  for(k=1,2,
    m=6*k; R=x^m-53; K=nfinit([R,[53,13]]); z=Mod(x+4,R);
    a=jfun(z-1); c=jfun(2-2/z);
    W=idealprimedec(K,53)[1]; S=idealprimedec(K,13);
    print([W.e,idealval(K,a-jfun(3),W),idealval(K,c-jfun(3/2),W)]);
    for(i=1,#S, if(idealval(K,z,S[i])>0,
      print([S[i].f,idealval(K,a,S[i]),idealval(K,c,S[i])])
    ))
  )
}
"""


def main():
    if sys.argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    r = subprocess.run(["gp", "-fq"], input=GP, capture_output=True,
                       check=True, text=True)
    if r.stderr.strip():
        raise RuntimeError(r.stderr)
    got = [ast.literal_eval(s) for s in r.stdout.splitlines()]
    want = [[7, 7, 10, -10], [6, 1, 1], [1, 0, -2],
            [12, 1, 1], [1, 0, -2]]
    if got != want:
        raise RuntimeError(f"Frobenius or local variation changed: {got!r}")
    print("Both factors vary to first order at 53 despite equal residual invariants; 13 separates the types.")


if __name__ == "__main__":
    main()
