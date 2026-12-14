#!/usr/bin/env python3
"""Detect independent radical extensions for two quartic abscissa orbits."""
from itertools import product
from math import prod
from sys import argv

from sympy import isprime, sqrt_mod


def hensel(z,q):
    q2 = q*q
    if (z**11-2)%q or not (11*z**10)%q:
        raise RuntimeError("no simple degree-one place")
    return (z-(z**11-2)*pow(11*z**10,-1,q2))%q2


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    for j,q in [(6,2687),(7,47),(7,13649687)]:
        if not isprime(q):
            raise RuntimeError("not a residue field")
        witnesses = []
        for a,b in product(sqrt_mod(2,q*q,all_roots=True),
                           sqrt_mod(3,q*q,all_roots=True)):
            w = j+a+b
            if (w**11-2)%q:
                continue
            z = hensel(w,q)
            if any(not (z-t)%q for t in range(1,5)):
                raise RuntimeError("bad reduction at a test place")
            for u,v in product((1,-1),repeat=2):
                C = [k+e*u*a+f*v*b for k in (6,7) for e,f in product((1,-1),repeat=2)]
                R = [(c-z)*prod(c-h for h in range(1,5)) for c in C]
                if any(r%(q*q)==0 for r in R):
                    raise RuntimeError("unexpected deep zero")
                witnesses.append([s for s,r in enumerate(R) if r%q==0])
        if q==47:
            if sorted(witnesses)!=[[0,4,7],[1,5,6],[2,5,6],[3,4,7]]:
                raise RuntimeError("the colliding witnesses at 47 changed")
        elif sorted(witnesses)!=[[k] for k in range(4*(j-6),4*(j-5))]:
            raise RuntimeError("the independent sign witnesses were lost")
    print("The quartic orbits are separated at 2687 and 13649687. "
          "The shared reductions at 47 fail to isolate the second orbit.")


if __name__=="__main__":
    main()
