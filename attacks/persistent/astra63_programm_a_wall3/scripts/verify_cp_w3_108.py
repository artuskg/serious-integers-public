#!/usr/bin/env python3
"""Check the critical projection and a finite correction with linked signs."""
from itertools import product
from sys import argv


def det(g):
    a,b,c,d = g
    return (a*d-b*c)%4


def sign(g):
    nonzero = [(0,1),(1,0),(1,1)]
    a,b,c,d = g
    perm = [nonzero.index(((a*x+b*y)%2,(c*x+d*y)%2)) for x,y in nonzero]
    return sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))%2


def fixed(g,N):
    a,b,c,d = g
    return all(v%N == 0 for v in (a-1,b,c,d-1))


def adjacent(g):
    a,b,c,d = g
    if c%2:
        return False
    return fixed((a,2*b,c//2,d),2)


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    units = [g for g in product(range(4),repeat=4) if det(g)%2]
    H = [(g,h) for g,h in product(units,repeat=2)
         if det(g)==det(h) and h[2]==2*sign(g)]
    kernel = [h for g,h in H if fixed(g,4)]
    if {g for g,h in H} != set(units) or len(kernel) != 8:
        raise RuntimeError("wrong image or projection kernel")
    if not all(adjacent(h) for h in kernel) or all(fixed(h,2) for h in kernel):
        raise RuntimeError("missing strict gain on the neighbour")
    for level,price in ((2,6),(4,96)):
        rows = [h for g,h in H if fixed(g,level)]
        if price*sum(adjacent(h) for h in rows) != len(H):
            raise RuntimeError("the active level does not absorb the correction")
        if 2*price*sum(fixed(h,2) for h in rows) != len(H):
            raise RuntimeError("the source did not lose the claimed factor")
    if all(adjacent(h) for g,h in H):
        raise RuntimeError("the extra torsion cannot be rational before projection")
    print("The sign condition ties the adjacent full level to the first "
          "component. The original lattice still costs a factor of two.")


if __name__ == "__main__":
    main()
