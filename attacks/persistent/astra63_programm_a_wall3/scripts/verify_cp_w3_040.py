#!/usr/bin/env python3
"""Local moduli derivatives on two primitive cubic pencils; requires GP."""
import argparse
import subprocess
from fractions import Fraction as F

GP = r"""
T=17*11^3*7^2;
motion(n,f,p)={
  my(K=nfinit(f),places=idealprimedec(K,p),J,V,W,r);
  if(!polisirreducible(f) || poldegree(minpoly(Mod(x^2,f)))!=3,
     error("field of t lost"));
  for(i=1,#places,
     J=places[i];
     if(idealval(K,4+27*x^4,J)>0,error("bad curve"));
     V=0; W=0;
     if(J.e>1,
       if(J.e!=2 || J.f!=1,error("uncontrolled ramification"));
       for(h=0,p-1,
         if(idealval(K,x-h,J)==1,V=1);
         if(idealval(K,x^2-h,J)==1,W=1)
       )
     );
     print(n," ",p," ",J.e," ",J.f," ",idealval(K,K.diff,J)," ",V," ",W)
  )
};
for(i=1,3,p=[7,11,17][i];motion(1,x^3+x^2-T,p);motion(2,x^3-3*x-T,p));
motion(3,x^3-3*x-13,11);
"""


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--self-test", action="store_true", required=True)
    arg.parse_args()
    test = subprocess.run(["gp", "-fq"], input=GP, text=True,
                          capture_output=True, check=True, timeout=30)
    if test.stderr:
        raise ValueError(test.stderr)
    seen = {}
    for line in test.stdout.splitlines():
        n, p, e, f, d, marked, base = map(int, line.split())
        row = seen.setdefault((n, p), [0, 0, 0, 0])
        for i, value in enumerate((e, d, marked, base)):
            row[i] += F(f*value, 3)
    if any(t[0] != 1 for t in seen.values()) or len(seen) != 7:
        raise ValueError("incomplete prime decomposition")
    q = F(1, 3)
    if (seen[1, 17][1:] != [q, q, 0] or seen[1, 11][1:] != [q, 0, 0]
            or seen[1, 7][1:] != [0, 0, 0]):
        raise ValueError(("valuation-one condition", seen))
    if seen[3, 11][1:] != [q, q, q] or any(
            any(v[1:]) for (n, p), v in seen.items() if n == 2):
        raise ValueError(("transverse controls", seen))
    print("PASS: same ground different, three distinct pointed"
          " and unpointed tangent patterns")


if __name__ == "__main__":
    main()
