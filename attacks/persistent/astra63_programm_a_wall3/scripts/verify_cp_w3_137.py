#!/usr/bin/env python3
"""Evaluate actual finite translation orbits, including the norm characters."""
from itertools import product
from math import gcd
from sys import argv

from sympy import kronecker_symbol


def table(places):
    # Coordinate-wise translation by elements of (Z/12)^2 on three roots.
    # Accumulate each attainable output together with its incoming parity.
    states={((),0)}
    for columns in places:
        choices=set()
        for x,y in product(range(12),repeat=2):
            row=tuple((a*x+b*y)%12 for a,b in columns)
            choices.add((row,x%2+2*(y%2)))
        states={(s+t,h^j) for s,h in states for t,j in choices}
    return {p:frozenset(s for s,h in states if h==p) for p in range(4)}


def orbit(D,m):
    data=table(D)
    boxes=set()
    # The two branch-one cubics have identical normalizing square classes.
    for v in range(24):
        if gcd(v,24)!=1:continue
        boxes.add(tuple(data[3 if kronecker_symbol(c**m,v)==-1 else 0]
                        for c in [-6,-1,-2,-3]))
    if any(all(x&y for x,y in zip(a,b)) for a,b in product(boxes,repeat=2) if a!=b):
        raise RuntimeError("overlapping distinct sign boxes")
    return len(data[0]),sum(len(a)*len(b)*len(c)*len(d) for a,b,c,d in boxes)


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    common=([(3,3),(0,4)],[(6,6),(4,0)],[(6,6)])
    different=common[:2]+([(6,0)],)
    axis=([(3,0),(0,4)],[(6,0),(4,0)],[(6,0)])
    full=tuple(list(t)+[(0,6)] for t in common)
    for D,m,expected in [(common,3,(72,72**4)),(different,3,(144,144**4)),
                         (axis,3,(72,8*72**4)),(full,3,(288,8*288**4)),
                         (axis+([(6,0)],),4,(144,144**4))]:
        if orbit(D,m)!=expected:
            raise RuntimeError(("wrong joint orbit",D))
    print("Direct twelfth-division orbits distinguish a changed common "
          "direction, the odd norm factor and its disappearance in even degree.")


if __name__=="__main__":
    main()
