#!/usr/bin/env python3
"""Cusp orders through a 5-isogeny and correlated nonsplit translations."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import subprocess

GP = r"""
{
  E=ellinit([1-b,-b,-b,0,0]);
  if(ellmul(E,[0,0],5)!=[0],error("wrong marked point"));
  Y=ellinit(ellisogeny(E,[0,0],1));
  F=b^2-11*b-1;
  if(poldisc(F)!=125,error("wrong branch divisor"));
  for(i=1,2,
    fun=[E.j,Y.j][i]; den=denominator(fun);
    inf=poldegree(numerator(fun))-poldegree(den);
    pair=[valuation(den,F),valuation(den,b),inf];
    if(pair!=[[1,5,5],[5,1,1]][i],error("cuspidal pole divisor")));
  print("Tate pencil: distinguished and transverse 5-isogeny orders separated")
}
"""


def nonsplit():
    vectors = list(product(range(5), repeat=2))
    nonzero = [v for v in vectors if any(v)]
    forms = [v for v in nonzero if v < tuple(-x % 5 for x in v)]
    hist = Counter()
    for a, b in nonzero:
        # Multiplication by a+b*sqrt(2) on F25.
        fixed = [(s, t) for s, t in forms
                 if ((a-1)*s+b*t) % 5 == 0 and (2*b*s+(a-1)*t) % 5 == 0]
        if not fixed:
            hist[0] += len(vectors)
            continue
        for x, y in vectors:
            # The second component is sqrt(2) times the first.
            hits = sum(bool((s*x+t*y) % 5 or (2*s*y+t*x) % 5) for s, t in fixed)
            hist[hits] += 1
    mean = Fraction(sum(k*v for k, v in hist.items()), sum(hist.values()))
    if mean != Fraction(12, 25) or set(hist) != {0, 12}:
        raise ValueError("proper translation submodule gave wrong cusp law")
    print("correlated translation mean", mean)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    proc = subprocess.run(["gp", "-fq"], input=GP, text=True,
                          capture_output=True, check=True)
    if proc.stderr.strip() or "orders separated" not in proc.stdout:
        raise ValueError(proc.stderr + proc.stdout)
    print(proc.stdout.strip())
    nonsplit()
