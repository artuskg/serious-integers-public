#!/usr/bin/env python3
"""Test two formal motions of identical order at tame and wild primes."""
import argparse
import subprocess
from fractions import Fraction as F

CODE = r"""
E=ellinit([-1,0]); V=ellformalexp(E,20,t);
P=Polrev(Vec(subst(V,t,5*serreverse(V)))~,t)*t;
print(Vec(P));
ordval(f,e)={
  my(g=lift(Mod(f,t^e-5)));
  if(!g,return(+oo));
  return(vecmin(vector(e,i,if(polcoef(g,i-1)==0,+oo,i-1+e*valuation(polcoef(g,i-1),5)))))
};
test(e,b)={
  my(T=t^5+b*t^6,Q=subst(P,t,x+2*t)-T,r,R,z);
  R=vector(6,i,min(21-(i-1),ordval(polcoef(Q,i-1),e)));
  r=R[1];
  if(r>=21 || R[6]!=0 || gcd(r,5)>1,error("unresolved initial form"));
  for(i=1,4,if(5*R[i+1]<=(5-i)*r,error("extra Newton face")));
  print(e," ",b," ",r," ",ordval(deriv(T,t),e)," ",R[2])
};
for(e=10,11,for(b=0,1,test(e,b)))
"""


def experiment():
    result = subprocess.run(["gp", "-fq"], text=True, input=CODE,
                            capture_output=True, check=True, timeout=30)
    if result.stderr:
        raise ValueError(result.stderr)
    rows = result.stdout.splitlines()
    if not rows or not rows[0].endswith("1248, 0, 0, 0, 5, 0]"):
        raise ValueError(("unexpected elliptic series", rows))
    return {tuple(s[:2]): tuple(s[2:]) for row in rows[1:]
            if (s := list(map(int, row.split())))}


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--self-test", action="store_true", required=True)
    arg.parse_args()
    data = experiment()
    answers = {}
    for (e, b), (r, c, linear) in data.items():
        if linear != e:
            raise ValueError("unexpected linear coefficient")
        base = F(e-1, e) + int(e % 5 == 0)
        tau = max(0, base - F(c, e))
        absolute = base + 1 - F(4*(r-1), 5*e)
        ceiling = max(base + F(1, e), 1 + tau) + F(1, 4)
        if absolute > ceiling:
            raise ValueError(("upper bound exceeded", e, b, absolute, ceiling))
        answers[e, b] = (tau, absolute, ceiling)
    if answers[11, 0][:2] != (0, F(61, 55)) or answers[11, 1][:2] != (
            F(5, 11), F(85, 55)):
        raise ValueError("tame derivative does not separate the two sections")
    if answers[11, 1][1] <= answers[11, 0][2]:
        raise ValueError("full splitting costs may still overlap")
    wild = answers[10, 0]
    if wild[1] <= 1 + wild[0] + F(1, 4):
        raise ValueError("the unsaturated upper estimate was not excluded")
    print("PASS: formal elliptic motions separate at identical order,"
          " and the wild base forces saturation")


if __name__ == "__main__":
    main()
