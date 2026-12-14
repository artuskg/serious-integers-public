#!/usr/bin/env python3
"""Compute Kummer fibre degrees on actual isogenous targets and compare orbits."""
from ast import literal_eval
from math import gcd
from subprocess import run
from sys import argv

GP = r"""
j0=ellinit([-1,1]).j;
P2=subst(polmodular(2,0,x,y),x,j0);
P3=subst(polmodular(3,0,x,y),x,j0);
P4=polresultant(subst(P2,y,x),polmodular(2,0,x,y),x)/(y-j0)^3;
P6=polresultant(subst(P2,y,x),polmodular(3,0,x,y),x);
{for(i=1,4,
  P=[P2,P3,P4,P6][i];
  N=polredbest(P,1);
  K=nfinit(N[1]); j=N[2]; c=j/(1728-j);
  E=ellinit([3*c,2*c],K);
  d2=elldivpol(E,2,x); d3=elldivpol(E,3,x);
  d4=elldivpol(E,4,x)/d2;
  d6=elldivpol(E,6,x)/(d2*d3);
  print([poldegree(K.pol),vector(4,k,vecsort(apply(poldegree,Vec(nffactor(K,[d2,d3,d4,d6][k])[,1]))))])
)}
"""

LEVELS = (2, 3, 4, 6)


def graph(n, v):
    """Generate signed orbits starting with the reverse cyclic line."""
    def rep(a, b):
        return min((a % v, b % v), (-a % v, -b % v))

    remaining = {rep(a, b) for a in range(v) for b in range(v)
                 if gcd(a, b, v) == 1}
    sizes = []
    while remaining:
        start = (0, 1) if not sizes else min(remaining)
        todo = [start]
        seen = set()
        while todo:
            pair = todo.pop()
            if pair in seen:
                continue
            seen.add(pair)
            a, b = pair
            todo.extend([rep(a, a + b), rep(a + n*b, b)])
            for t in range(2, v):
                if gcd(t, v) == 1:
                    todo.extend([rep(t*a, b), rep(a, t*b)])
        remaining.difference_update(seen)
        sizes.append(len(seen))
    return sizes


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    result = run(["gp", "-fq", "-s", "256000000"], text=True,
                 input=GP, capture_output=True, check=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    records = [literal_eval(line) for line in result.stdout.splitlines()]
    if [d for d, _ in records] != [3, 4, 6, 12]:
        raise RuntimeError(f"wrong quotient invariants {records}")
    for n, (_, factors) in zip(LEVELS, records):
        if len(factors) != len(LEVELS):
            raise RuntimeError("missing primitive polynomial")
        for v, row in zip(LEVELS, factors):
            sizes = graph(n, v)
            if row != sorted(sizes) or row[0] != sizes[0]:
                raise RuntimeError(f"orbit mismatch {n=} {v=} {row=} {sizes=}")
            if (1 in row) != (n % v == 0):
                raise RuntimeError(f"twist criterion fails {n=} {v=} {row=}")
    print("Primitive factors agree with signed orbits on the quotient fields. "
          "Quotient degree four has two rational order-four abscissae.")


if __name__ == "__main__":
    main()
