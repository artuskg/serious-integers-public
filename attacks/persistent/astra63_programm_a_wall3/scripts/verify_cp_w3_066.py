#!/usr/bin/env python3
"""Local conductor cutoffs from p-maximal orders, including a ramified base."""
import argparse
import ast
from fractions import Fraction
import subprocess

GP = r"""
{
  H=polcompositum(x^2+x+1,x^3-4,2);
  L=polcompositum(H,x^2-2,2);
  M=polcompositum(H,(x^3-1)^2-18,2);
  N=polcompositum(L,x^3-3,2);
  T=[L,M,N];
  for(i=1,3,
    if(poldegree(T[i])!=[12,36,36][i] || !polisirreducible(T[i]),
       error("degree drop or reducible resultant")));
  print(vector(3,i,valuation(nfdisc([T[i],[3]]),3)));
  Z=x^4+x^3+x^2+x+1;
  if(!polisirreducible(Z),error("cyclotomic data"));
  E=polcompositum(Z,x^2-5,0);
  if(#E!=2,error("expected quadratic cyclotomic subfield"));
  W=polcompositum(Z,(x^5-1)^2-5);
  if(#W!=2,error("two conjugate quadratic embeddings needed"));
  U=W[1];
  V=polcompositum(Z,x^5-5,2);
  if(!polisirreducible(U) || !polisirreducible(V),error("ramified example"));
  print(vector(3,i,valuation(nfdisc([[Z,U,V][i],[5]]),5)));
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    proc = subprocess.run(["gp", "-fq", "-s", "256000000"], input=GP, text=True,
                          capture_output=True, check=True)
    if proc.stderr.strip():
        raise ValueError(proc.stderr)
    first, second = [ast.literal_eval(s) for s in proc.stdout.splitlines()]
    if first[0] != 14 or second[0] != 3:
        raise ValueError("functional fields changed")
    # In the first tower the base is unramified quadratic, in the second it is
    # ramified quadratic of different exponent one.
    for (dl, du, dn), p, residue, abs_e, rel_e, base_diff, expected in [
            (first, 3, 2, 6, 6, 0, (2, 8)),
            (second, 5, 1, 4, 2, 1, (4, 6))]:
        observed = tuple(Fraction(d-p*dl, residue*(p-1)) for d in (du, dn))
        cut = Fraction(p*abs_e, p-1) - Fraction(dl, residue) + rel_e*base_diff
        if observed != expected or observed != (cut, cut+rel_e):
            raise ValueError("unit and valuation conductors not separated")
        print("p =", p, "unit and valuation conductors", *observed)


if __name__ == "__main__":
    main()
