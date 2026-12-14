#!/usr/bin/env python3
"""A displaced rank-one support on the two adjacent elliptic models."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""default(realprecision,76);
E=ellinit([0,9,0,48,0]);Q=[4,20];iso=ellisogeny(E,[0,0]);a=[1,-9,0,0];
F=ellchangecurve(ellinit(iso[1]),a);
R=ellchangepoint(ellisogenyapply(iso[2],Q),a);
S=elladd(F,ellmul(F,R,2),[0,0]);d=ellisogeny(F,[0,0]);b=[2,18,0,0];
W=ellchangepoint(ellisogenyapply(d[2],S),b);

if(W!=ellmul(E,Q,4),error("dual row"));
h0=ellheight(F,R)/8+ellheight(F,S)/4;
h1=ellheight(E,Q)/4+ellheight(E,W)/8;
print([R,ellorder(E,Q),ellorder(F,ellsub(F,S,ellmul(F,R,2))),abs(h0-h1)<10^-60,floor(h0*10^12)])
"""


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    proc = run(["gp", "-fq"], input=GP, text=True, capture_output=True,
               check=True)
    if proc.stderr.strip():
        raise RuntimeError(proc.stderr)
    got = literal_eval(proc.stdout)
    if got != [[25,-40], 0, 2, 1, 2161322288431]:
        raise RuntimeError(f"point, component or canonical height mismatch {got}")
    print("The degree-two change removes the nonzero component in the row "
          "image. Both independently evaluated polarization heights agree.")


if __name__ == "__main__":
    main()
