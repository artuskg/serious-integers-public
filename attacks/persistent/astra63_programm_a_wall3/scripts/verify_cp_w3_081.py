#!/usr/bin/env python3
"""Actual line fields and projective Galois groups for a rational non-CM source."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""
E=ellinit([-1,1]);
{
  forprime(p=3,7,
    R=subst(polmodular(p,0,x,y),x,E.j);
    if(!polisirreducible(R),error("line orbit split"));
    D=nfdisc(R); G=polgalois(R);
    print([p,poldegree(R),G[1],valuation(D,23),valuation(D,p)])
  )
}
"""


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    proc = run(["gp", "-fq", "-s", "128000000"], input=GP, check=True,
               text=True, capture_output=True)
    if proc.stderr.strip():
        raise RuntimeError(proc.stderr)
    got = [literal_eval(s) for s in proc.stdout.splitlines()]
    if got != [[3, 4, 24, 2, 3], [5, 6, 120, 4, 5], [7, 8, 336, 6, 5]]:
        raise RuntimeError(f"line degree, projective order or ramification mismatch: {got}")
    print("The line fields have full projective normal closures and ramify at the multiplicative prime.")


if __name__ == "__main__":
    main()
