#!/usr/bin/env python3
"""Actual projection and isolation costs on unequal-depth modules."""
from itertools import product
from math import prod
from sys import argv

moduli = (4,4,2)
identity = (1,0,0,1)
zero = (0,0)
e = (1,0)
f = (0,1)
w = (0,2)


def matrices(q):
    return [(a,b,c,d) for a,b,c,d in product(range(q),repeat=4)
            if (a*d-b*c)%q == 1]


def act(h,x,q):
    a,b,c,d = h
    u,v = x
    return ((a*u+b*v)%q,(c*u+d*v)%q)


def analyse(gens):
    C = {tuple(tuple(sum(c*x[i][j] for c,x in zip(cs,gens))%q
                     for j in range(2)) for i,q in enumerate(moduli))
         for cs in product(range(4),repeat=len(gens))}
    if any(sum(xi != zero for xi in x)==1 for x in C):
        raise RuntimeError("unexpected pure element")
    groups = tuple(map(matrices,moduli))
    H = [h for h in product(*groups)
         if all(tuple(act(hi,xi,q) for hi,xi,q in zip(h,x,moduli)) in C
                for x in gens)]
    def image(i, fixed):
        return {h[i] for h in H if all(h[j] == identity for j in fixed)}

    sides = []
    for i in range(3):
        left = image(i,range(i))
        right = image(i,range(i+1,3))
        sides.append((len(left),len(right)))
        q = moduli[i]
        for a,b in product(left,right):
            delta = tuple(x-y for x,y in zip(a,identity))
            eps = tuple(x-y for x,y in zip(b,identity))
            for z in {x[i] for x in gens}-{zero}:
                if act(delta,act(eps,z,q),q) != zero:
                    raise RuntimeError("product escaped pure preservation")
    isolation = [len(image(i,set(range(3))-{i})) for i in range(3)]
    return len(C),len(H),prod(map(len,groups))//len(H),sides,isolation


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    graph = [(e,e,zero),(f,f,zero),(zero,(2,0),e),(zero,w,f)]
    flags = [(e,e,zero),(w,zero,e),(zero,w,e)]
    if analyse(graph) != (64,48,288,[(48,1),(1,8),(1,6)],[1,1,1]):
        raise RuntimeError("graph action or gluing index")
    if analyse(flags) != (16,32,432,[(8,2),(2,8),(2,2)],[2,2,2]):
        raise RuntimeError("flag action or conditional projection")
    print("The two orders give different projected subgroups. Their "
          "differences compose into the pure action on both kernels.")


if __name__ == "__main__":
    main()
