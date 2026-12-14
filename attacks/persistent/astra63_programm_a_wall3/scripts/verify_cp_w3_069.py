#!/usr/bin/env python3
"""Residual line sieve, including a completely split Frobenius at 73."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import subprocess

GP = r"""
{
  aa=[0,1,1,-2,0]; E=ellinit(aa,73);
  if(ellgroup(E)!=[27,3],error("wrong local group"));
  z=ffgen(73^3,'z); ep=ellinit(aa,z); xn=ellxn(ep,3); S=[[0,0],[1,0]];
  h=1-42*x^2-107*x^3-147*x^4;
  pars=polrootsmod(h,73);
  if(#pars!=4,error("not completely split"));
  for(i=1,2,
    x0=polrootsmod(xn[1]-S[i][1]*xn[2],z)[1]; Q=[x0,ellordinate(ep,x0)[1]];
    if(ellmul(ep,Q,3)!=S[i],Q=ellneg(ep,Q));
    if(ellmul(ep,Q,3)!=S[i],error("wrong third-division lift"));
    W=ellsub(ep,[Q[1]^73,Q[2]^73],Q);
    if(W==[0] || ellmul(ep,W,3)!=[0],error("wrong Frobenius difference"));
    t=-1/(3*W[1]+1);
    if(t!=[46,9][i] || subst(h,x,t)!=0,error("wrong toric line")));
  print("Frobenius at 73: distinct lines at 46 and 9")
}
"""


def sieve_average(b):
    vectors = list(product(range(3), repeat=2))
    forms = [(1, 0), (1, 1), (1, 2), (0, 1)]
    hist = Counter()
    for a, x, y, d in product(range(3), repeat=4):
        if (a*d-x*y) % 3 == 0:
            continue
        fixed = [(s, t) for s, t in forms
                 if (s*(a-1)+t*y) % 3 == 0 and (s*x+t*(d-1)) % 3 == 0]
        if not fixed:
            hist[0] += len(vectors)**b
            continue
        for translations in product(vectors, repeat=b):
            hits = sum(any((s*i+t*j) % 3 for i, j in translations) for s, t in fixed)
            hist[hits] += 1
    mean = Fraction(sum(k*v for k, v in hist.items()), sum(hist.values()))
    if mean != [Fraction(1, 3), Fraction(4, 9)][b-1]:
        raise ValueError("incorrect sieve density")
    if max(hist) != (3 if b == 1 else 4):
        raise ValueError("split Frobenius missing from distribution")
    return mean


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    proc = subprocess.run(["gp", "-fq"], input=GP, text=True,
                          capture_output=True, check=True)
    if proc.stderr.strip() or "distinct lines at 46 and 9" not in proc.stdout:
        raise ValueError(proc.stderr + proc.stdout)
    print(proc.stdout.strip())
    print("sieve exponents", sieve_average(1), sieve_average(2))


if __name__ == "__main__":
    main()
